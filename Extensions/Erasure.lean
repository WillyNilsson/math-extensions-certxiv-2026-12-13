import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic certificates for erasing a trusted helper's residual
systems. The inequalities here are scalar. The application to local
measurements and channel fidelity is in the manuscript. -/
namespace Extensions.Erasure
noncomputable section

def score (c x : ℝ) := (1+c)*x/(c+x)
def slope (c x : ℝ) := (1+c)*c/(c+x)^2

/-- Concavity certificate with its exact nonnegative remainder. -/
theorem tangent (c a x : ℝ) (hc : 0<c) (ha : 0≤a) (hx : 0≤x) :
    score c a + slope c a*(x-a) - score c x =
      (1+c)*c*(x-a)^2/((c+a)^2*(c+x)) := by
  unfold score slope
  have p : 0 < c+a := by positivity
  have q : 0 < c+x := by positivity
  field_simp
  ring

def majorant (c s t : ℝ) :=
  score c (s*(2/3)) + slope c (s*(2/3)) * (s*t-s*(2/3)) -
    (1+c)*c*(s*t-s*(2/3))^2/((c+s*(2/3))^2*(c+2*s))

/-- The upper quadratic is exact at 2/3 and 2, the two distinct
intensities of the tetrahedral measurement on a frame vector. -/
theorem upper (c s t : ℝ) (hc : 0<c) (hs : 0≤s) (ht : 0≤t) (bound : t≤2) :
    score c (s*t) ≤ majorant c s t := by
  unfold majorant
  have tangent' := tangent c (s*(2/3)) (s*t) hc (by positivity) (by positivity)
  have a : 0 ≤ (1+c)*c*(s*t-s*(2/3))^2 := by positivity
  have b : 0 < (c+s*(2/3))^2*(c+s*t) := by positivity
  have d : (c+s*(2/3))^2*(c+s*t) ≤ (c+s*(2/3))^2*(c+2*s) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  linarith only [tangent',div_le_div_of_nonneg_left a b d]

/-- At the two tetrahedral moments only the values at these two
nodes enter the mean. This gives the sharp single-copy constant. -/
theorem constant :
    let c := 2 / Real.sqrt 3
    (score c 2 + 3*score c (2/3))/4 = (2 + Real.sqrt 3)/4 := by
  dsimp only [score]
  have s : 0 < Real.sqrt 3 := by positivity
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * Real.sqrt 3) sq]

/-- Clipping an unnormalized amplitude distribution loses mass
controlled by its collision sum. -/
theorem clip_loss {I : Type*} [Fintype I] (u : I → ℝ) (a : ℝ)
    (pa : 0<a) :
    (∑ i, u i) - (∑ i, min (u i) a) ≤ (∑ i, (u i)^2)/a := by
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ pa).mpr
  rcases le_total (u i) a with h|h
  · rw [min_eq_left h,sub_self,zero_mul]
    exact sq_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_nonneg (u i - a)]

end
end Extensions.Erasure
