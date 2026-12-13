import Extensions.Certificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! Estimates for multiscale rectangle approximations. The characteristic
polynomial divisibility and the spectral reduction are written arguments. -/

namespace Extensions.Pruning
open Finset
noncomputable section

/-- Scalar potential for the moduli of the nonzero eigenvalues. -/
theorem logarithmic_gain (M x : ℝ) (hm : 2 ≤ M) (hx : 0 < x) :
    (Real.log (M / 2) + 1/4) * (2*x - x^2) ≤ Real.log (M / x) := by
  have pm : 0 < M := by linarith
  have a : 0 ≤ Real.log (M / 2) := Real.log_nonneg (by linarith)
  have b := Real.log_le_sub_one_of_pos (show 0 < x / 2 from by linarith)
  have c := mul_nonneg a (sq_nonneg (x - 1))
  have e : Real.log (M / x) = Real.log (M / 2) - Real.log (x / 2) := by
    rw [Real.log_div pm.ne' hx.ne', Real.log_div pm.ne' (by norm_num : (2:ℝ) ≠ 0),
        Real.log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)]
    ring
  linarith only [b, c, e, sq_nonneg (x - 2)]

/-- Input the sum of squared residuals and the product estimate on the
nonzero spectrum. The gain is uniform even at modulus two. -/
theorem spectral_certificate {I : Type*} [Fintype I] (x : I → ℝ)
    (M a r size error : ℝ) (hm : 2 ≤ M) (hx : ∀ i, 0 < x i)
    (polynomial : (∑ i, Real.log (M / x i)) ≤ r * Real.log (M * a))
    (schur : size - error ≤ ∑ i, (2 * x i - (x i)^2)) :
    (Real.log (M/2) + 1/4) * (size - error) ≤ r * Real.log (M*a) := by
  have h : 0 ≤ Real.log (M/2) := Real.log_nonneg (by linarith)
  refine (mul_le_mul_of_nonneg_left schur (by linarith :
    0 ≤ Real.log (M/2) + 1/4)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => logarithmic_gain M (x i) hm (hx i))).trans polynomial

/-- A common bounded gain per cell can be charged once across several
different tail events. Neither the events nor the tests need be independent. -/
theorem joint_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    [DecidableEq Ω] (weight gain : Ω → ℝ) (tail : E → Finset Ω) (budget : E → ℝ)
    [DecidablePred (fun u => ∀ e, u ∉ tail e)] (hn : ∀ u, 0 ≤ gain u) (hw : ∀ u, gain u ≤ weight u)
    (bounds : ∀ e, (∑ u ∈ tail e, gain u) ≤ budget e) :
    (∑ u, gain u) ≤
      (∑ u ∈ univ.filter (fun u => ∀ e, u ∉ tail e), weight u) + ∑ e, budget e := by
  classical
  calc
    _ ≤ ∑ u, ((if ∀ e, u ∉ tail e then weight u else 0) +
         ∑ e, if u ∈ tail e then gain u else 0) := by
      apply sum_le_sum
      intro u _
      split
      · apply le_add_of_le_of_nonneg (hw u)
        exact sum_nonneg (fun _ _ => by split <;> [exact hn u; exact le_rfl])
      · rename_i h
        push Not at h
        obtain ⟨e,he⟩ := h
        rw [zero_add]
        have b := single_le_sum (f := fun i => if u ∈ tail i then gain u else 0)
          (fun _ _ => by split <;> [exact hn u; exact le_rfl]) (mem_univ e)
        simpa [he] using b
    _ ≤ _ := by
      rw [sum_add_distrib, sum_filter, sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset E))]
      apply add_le_add le_rfl
      apply sum_le_sum
      intro e _
      simpa [← sum_filter] using bounds e

end
end Extensions.Pruning
