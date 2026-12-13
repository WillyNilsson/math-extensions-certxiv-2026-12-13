import Extensions.Certificate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! A geometric reduction for a finite set of relays on a metric tree.
The one-shot quantum interpretation requires the separate Schmidt-rank and
state synthesis arguments in the paper. -/

namespace Extensions
open Finset
noncomputable section

/-- Each tree edge is sliced at the finitely many projected vertices.
The slices are indexed by a common nonempty type. Zero length padding
can duplicate a real slice. For any proposed network, one can pick a
single cut per edge, simultaneously, with no increase of total cost. -/
theorem select_slices {T I E : Type*} [Fintype T] [Fintype I] [Nonempty I] [Fintype E]
    (len : T → I → ℝ) (sep : T → I → E → ℝ) (cost count : E → ℝ)
    (hlen : ∀ t i, 0 ≤ len t i) (hcount : ∀ e, 0 ≤ count e)
    (metric : ∀ e, (∑ t, ∑ i, len t i * sep t i e) ≤ cost e) :
    ∃ choice : T → I,
      (∀ t j, ∑ e, sep t (choice t) e * count e ≤ ∑ e, sep t j e * count e) ∧
      (∑ t, (∑ i, len t i) * (∑ e, sep t (choice t) e * count e)) ≤
        ∑ e, cost e * count e := by
  classical
  have pick : ∀ t, ∃ i, ∀ j, (∑ e, sep t i e * count e) ≤ ∑ e, sep t j e * count e := by
    intro t
    obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset I)
      (fun i => ∑ e, sep t i e * count e) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose c hc using pick
  refine ⟨c, hc, ?_⟩
  calc
    _ ≤ ∑ t, ∑ i, len t i * (∑ e, sep t i e * count e) := by
      refine sum_le_sum fun t _ => ?_
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc t i) (hlen t i)
    _ = ∑ e, (∑ t, ∑ i, len t i * sep t i e) * count e := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset T))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (metric e) (hcount e)

/-- Simultaneous, ordered loss accounting. The estimate for the discarded
piece at step j must hold on the vector after all previous projections.
There is no pairwise commutativity assumption. -/
theorem ordered_loss {X : Type*} (score : X → ℝ) (P : ℕ → X → X)
    (v : ℕ → X) (err : ℕ → ℝ) (n : ℕ)
    (evolve : ∀ j < n, v (j+1) = P j (v j))
    (localBound : ∀ j < n, score (v j) - score (P j (v j)) ≤ err j) :
    score (v 0) ≤ score (v n) + ∑ j ∈ range n, err j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => evolve j (Nat.lt_succ_of_lt hj))
      (fun j hj => localBound j (Nat.lt_succ_of_lt hj))
    have step := localBound n n.lt_succ_self
    rw [sum_range_succ, evolve n n.lt_succ_self]
    linarith

/-- Cost and rank certificates imply the same optimum in two models.
The quadratic fidelity and tensor-network semantics are supplied separately. -/
theorem common_optimum {X Y : Type*} (scoreX : X → ℝ) (scoreY : Y → ℝ)
    (reduce : ∀ x, ∃ y, scoreX x ≤ scoreY y)
    (realize : ∀ y, ∃ x, scoreY y ≤ scoreX x)
    (limit : ℝ) :
    (∀ x, scoreX x ≤ limit) ↔ (∀ y, scoreY y ≤ limit) := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := realize y
    exact hx.trans (h x)
  · intro h x
    obtain ⟨y, hy⟩ := reduce x
    exact hy.trans (h y)

end
end Extensions
