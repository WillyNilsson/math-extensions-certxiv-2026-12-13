import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite packing certificate. All scalar quantities are in a common unit.
The hypotheses describe inequalities, not quantum channels. -/

namespace Extensions
open Finset
noncomputable section

variable {E K : Type*} [Fintype E] [Fintype K]

/-- Every gap is the sum of unused edge price and excess supply above demand. -/
theorem slack_identity (cost x : E → ℝ) (load : K → E → ℝ) (demand w : K → ℝ) :
    (∑ e, cost e * x e) - (∑ k, w k * demand k) =
      (∑ e, (cost e - ∑ k, w k * load k e) * x e) +
      (∑ k, w k * ((∑ e, load k e * x e) - demand k)) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset K))]
  linarith

/-- Weak duality with arbitrary signed coefficients and nonnegative budgets. -/
theorem certificate_bound (cost x : E → ℝ) (load : K → E → ℝ) (demand w : K → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hw : ∀ k, 0 ≤ w k)
    (feasible : ∀ k, demand k ≤ ∑ e, load k e * x e)
    (prices : ∀ e, (∑ k, w k * load k e) ≤ cost e) :
    (∑ k, w k * demand k) ≤ ∑ e, cost e * x e := by
  apply sub_nonneg.mp
  rw [slack_identity cost x load demand w]
  exact add_nonneg
    (sum_nonneg fun e _ => mul_nonneg (sub_nonneg.mpr (prices e)) (hx e))
    (sum_nonneg fun k _ => mul_nonneg (hw k) (sub_nonneg.mpr (feasible k)))

/-- If each demand drops by a known multiple of an error, a dual certificate
remains valid with exactly the corresponding aggregate loss. -/
theorem loss_budget (cost x : E → ℝ) (load : K → E → ℝ) (demand w rate : K → ℝ)
    (loss : ℝ) (hx : ∀ e, 0 ≤ x e) (hw : ∀ k, 0 ≤ w k)
    (feasible : ∀ k, demand k - rate k * loss ≤ ∑ e, load k e * x e)
    (prices : ∀ e, (∑ k, w k * load k e) ≤ cost e) :
    (∑ k, w k * demand k) ≤ (∑ e, cost e * x e) + (∑ k, w k * rate k) * loss := by
  have h := certificate_bound cost x load (fun k => demand k - rate k * loss) w
    hx hw feasible prices
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul] at h
  exact sub_le_iff_le_add.mp h

end
end Extensions
