import Extensions.Pruning
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A sharper scalar estimate suggested by Claude Fable, followed by
a contact-point formulation with a variable intercept. -/
namespace Extensions.Pruning
open Real Finset
noncomputable section

/-- The positive root from a tangent to log at one. -/
def fableConstant (M : ℝ) : ℝ :=
  (log M + Real.sqrt ((log M)^2-1))/2

theorem fable_gain (M x : ℝ) (hm : 3 ≤ M) (hx : 0 < x) :
    fableConstant M * (2*x - x^2) ≤ log (M/x) := by
  have pm : 0 < M := by linarith
  have h : 1 ≤ log M :=
    (show (1:ℝ) ≤ log 3 by linarith only [Real.log_three_gt_d9]).trans
      (log_le_log (by norm_num) hm)
  let c := fableConstant M
  have cp : 0 < c := by unfold c fableConstant; linarith [Real.sqrt_nonneg ((log M)^2-1)]
  have a : 4*c*(log M-c) = 1 := by
    unfold c fableConstant
    nlinarith only [Real.sq_sqrt (show 0 ≤ (log M)^2-1 by nlinarith)]
  have b : c*(2*x-x^2) ≤ log M-(x-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
    nlinarith only [sq_nonneg (2*c*(x-1)-1),a]
  rw [log_div pm.ne' hx.ne']
  exact b.trans (sub_le_sub_left (log_le_sub_one_of_pos hx) _)

/-- Slope for a tangent at z, with its corresponding intercept. -/
def slope (z : ℝ) := 1/(2*z*(z-1))
def intercept (M z : ℝ) := log (M/z) - slope z * (2*z-z^2)

/-- The residual quadratic makes the scalar loss explicit. -/
theorem contact_gain (M z x : ℝ) (hm : 0 < M) (hz : 1 < z) (hx : 0 < x) :
    slope z * (2*x-x^2) + intercept M z + slope z * (x-z)^2 ≤ log (M/x) := by
  have zp : 0 < z := by linarith
  have zn := (sub_pos.mpr hz).ne'
  have eq : slope z * (2*x-x^2) + intercept M z + slope z * (x-z)^2 =
      log (M/z) + 1 - x/z := by
    unfold intercept slope
    field_simp
    ring
  have g := log_le_sub_one_of_pos (div_pos hx zp)
  rw [log_div hx.ne' zp.ne'] at g
  rw [eq, log_div hm.ne' hx.ne', log_div hm.ne' zp.ne']
  linarith only [g]

/-- At every modulus at least two the tangent can be chosen through
the origin in gain coordinates. -/
theorem contact_exists (M : ℝ) (hm : 2 ≤ M) :
    ∃ z, 1 < z ∧ z ≤ 2 ∧ intercept M z = 0 ∧
        ∀ x : ℝ, 0 < x → slope z * (2*x-x^2) ≤ log (M/x) := by
  let f (z : ℝ) := 2*(z-1)*log (M/z) + z - 2
  have mp : 0 < M := by linarith
  have fc : ContinuousOn f (Set.Icc 1 2) := by
    intro x hx
    have xp : 0 < x := by linarith [hx.1]
    unfold f
    fun_prop (disch := positivity)
  have f1 : f 1 = -1 := by norm_num [f]
  have f2 : 0 ≤ f 2 := by
    unfold f
    linarith only [log_nonneg (show 1 ≤ M/2 by linarith)]
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc (by norm_num) fc
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) from ⟨by linarith, f2⟩)
  have zp : 1 < z := lt_of_le_of_ne hz.1 (by intro eq; rw [← eq, f1] at h; norm_num at h)
  have zn := (sub_pos.mpr zp).ne'
  have z0 : 0 < z := by linarith
  have b : intercept M z = 0 := by
    unfold f at h
    unfold intercept slope
    field_simp
    linarith only [h]
  refine ⟨z,zp,hz.2,b,fun x hx => ?_⟩
  have g := contact_gain M z x mp zp hx
  have cp : 0 < slope z := by unfold slope; have := sub_pos.mpr zp; positivity
  linarith only [g,b,mul_nonneg cp.le (sq_nonneg (x-z))]

/-- Summation preserves a nonpositive intercept even if the list of
nonzero eigenvalues is shorter than the matrix dimension. -/
theorem contact_certificate {I : Type*} [Fintype I] (x : I → ℝ)
    (M a r size error z : ℝ) (hm : 0 < M) (hz : 1 < z) (hb : intercept M z ≤ 0)
    (hx : ∀ i, 0 < x i) (hi : (Fintype.card I : ℝ) ≤ size)
    (polynomial : (∑ i, log (M / x i)) ≤ r * log (M * a))
    (schur : size - error ≤ ∑ i, (2 * x i - (x i)^2)) :
    slope z * (size - error) + intercept M z * size ≤ r * log (M*a) := by
  have cp : 0 < slope z := by
    have hp : 0 < z := by linarith
    have := sub_pos.mpr hz
    unfold slope
    positivity
  have u : ∀ i, slope z * (2*x i-(x i)^2) + intercept M z ≤ log (M/x i) := by
    intro i
    exact (le_add_of_nonneg_right (mul_nonneg cp.le (sq_nonneg (x i-z)))).trans
      (contact_gain M z (x i) hm hz (hx i))
  refine (add_le_add (mul_le_mul_of_nonneg_left schur cp.le)
    (mul_le_mul_of_nonpos_left hi hb)).trans ?_
  have t := (sum_le_sum (s := Finset.univ) (fun i _ => u i)).trans polynomial
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (intercept M z)] at t
  exact t

end
end Extensions.Pruning
