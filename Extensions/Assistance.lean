import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spectral-tail estimates for assisted EPR distillation. Hilbert spaces
may in particular be realifications of complex matrix spaces with their
Hilbert-Schmidt inner products. The inputs needed from the operator
estimates and measurement construction are explicit. -/
namespace Extensions.Assistance
open Finset
open scoped RealInnerProductSpace
noncomputable section

section
variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A tight frame, without independence assumptions on its coordinates,
preserves the total squared norm averaged over its weighted outcomes. -/
theorem frame (w : Z → ℝ) (s : Z → I → ℝ)
    (orth : ∀ i j, (∑ z, w z * (s z i * s z j)) = if i=j then 1 else 0)
    (u : I → E) :
    (∑ z, w z * ‖∑ i, s z i • u i‖^2) = ∑ i, ‖u i‖^2 := by
  have formula (z : Z) :
      ‖∑ i, s z i • u i‖^2 = ∑ i, ∑ j, (s z i * s z j) * ⟪u i,u j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply sum_congr rfl
    intro i _
    rw [inner_sum]
    apply sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [formula, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have group (j : I) (z : Z) :
      w z * (s z i * s z j * ⟪u i,u j⟫) =
      w z * (s z i*s z j) * ⟪u i,u j⟫ := by rw [mul_assoc (w z)]
  simp_rw [group, ← sum_mul, orth]
  simp [ite_mul]

/-- Passing from earlier cut tails to the new expected tail. The
projected norm of the actual vector is a, that of the comparison
is at most g, with square at most one quarter of a squared.
The residual matrices are u. -/
theorem eliminate (w a g : Z → ℝ) (s : Z → I → ℝ)
    (u : I → E) (x y : ℝ)
    (orth : ∀ i j, (∑ z, w z * (s z i * s z j)) = if i=j then 1 else 0)
    (wn : ∀ z, 0 ≤ w z) (an : ∀ z, 0 ≤ a z)
    (project : ∀ z, 4 * (g z)^2 ≤ (a z)^2)
    (dist : ∀ z, a z ≤ g z + ‖∑ i, s z i • u i‖)
    (cost : (∑ i, ‖u i‖^2) ≤ x+y) :
    (∑ z, w z * (a z)^2) ≤ 4*(x+y) := by
  calc
    _ ≤ 4 * ∑ z, w z * ‖∑ i, s z i • u i‖^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (wn z)
      have half : 2 * g z ≤ a z := by
        by_contra! h
        nlinarith [project z, an z]
      have h : a z ≤ 2 * ‖∑ i, s z i • u i‖ := by linarith [dist z]
      have b := pow_le_pow_left₀ (an z) h 2
      linarith
    _ ≤ _ := by
      rw [frame w s orth]
      linarith

end

/-- An adjoint test vector v of norm at most one controls the residual
after projection onto the line with coefficient inner v u. -/
theorem adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : E) (hv : ‖v‖ ≤ 1) (hu : ‖u‖=1) :
    ‖u-⟪v,u⟫ • v‖^2 ≤ 1-⟪v,u⟫^2 := by
  rw [norm_sub_sq_real, hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
     real_inner_smul_right, real_inner_comm u v]
  have h : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ⟪v,u⟫)]

/-- Tail control at a single cut from the norms a,b of the target
and adjoint test on its heavy subspace and the total residual d. -/
theorem heavy (a b d t : ℝ) (ha : 0 ≤ a) (ht' : t ≤ 1)
    (gap : a ≤ b+d) (small : b ≤ a*t) :
    (1-t)^2*a^2 ≤ d^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) ha) (by nlinarith) 2

/-- A finite adaptive tree, with the remaining depth available when
selecting the measurement. Its weights may depend on the entire history. -/
def terminal {X Z : Type*} [Fintype Z] (w : ℕ → X → Z → ℝ)
    (next : ℕ → X → Z → X) (cost : X → ℝ) : ℕ → X → ℝ
  | 0, x => cost x
  | n+1, x => ∑ z, w n x z * terminal w next cost n (next n x z)

/-- The factor 4 is paid per helper. No extra factor depending on
the number of terminal branches enters the average. -/
theorem iterate {X Z : Type*} [Fintype Z] (w : ℕ → X → Z → ℝ)
    (next : ℕ → X → Z → X) (mass : ℕ → X → ℝ)
    (wn : ∀ i x z, 0 ≤ w i x z)
    (step : ∀ i x, (∑ z, w i x z * mass i (next i x z)) ≤ 4 * mass (i+1) x)
    (n : ℕ) (x : X) :
    terminal w next (mass 0) n x ≤ 4^n * mass n x := by
  induction n generalizing x with
  | zero => simp [terminal]
  | succ n ih =>
    rw [terminal]
    calc
      _ ≤ ∑ z, w n x z * (4^n * mass n (next n x z)) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih _) (wn _ _ _)
      _ = 4^n * ∑ z, w n x z * mass n (next n x z) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (step n x) (by positivity)

/-- The heavy part of the final Schmidt vector has overlap amplitude
at most d. Even at small retained mass one can charge failure of a
projection step at the cost of the rejection threshold. -/
theorem exact_recovery (f a d u p : ℝ)
    (h : f ≤ (a+d)^2) (unit : a ≤ 1) (dn : 0 ≤ d)
    (accept : a^2-u ≤ p) : f ≤ p+u+2*d+d^2 := by
  nlinarith [mul_le_mul_of_nonneg_right unit dn]

end
end Extensions.Assistance
