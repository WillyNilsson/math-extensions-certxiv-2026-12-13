import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of the discrete three-terminal rounding and grid.
Statements here concern the displayed weights. The geometric rounding,
network protocol and probabilistic interpretations are separate. -/
namespace Extensions.Mesh
noncomputable section

def upper (m : ℕ) := (2*m+1)/3

theorem parameters (m : ℕ) (hm : 2 ≤ m) :
    2*m-1 ≤ 3*upper m ∧ 3*upper m ≤ 2*m+1 ∧
    2*upper m ≥ m ∧ upper m < m ∧ 1 ≤ 3*upper m - m := by
  unfold upper
  omega

def lanes (m u : ℝ) := 3*u-m+1
def tail (m u : ℝ) := u*(2*m+1-3*u)/(2*lanes m u)
def width (m u : ℝ) := 3*m+u+tail m u
def factor (m u : ℝ) := 4*m/width m u
def load (m u : ℝ) :=
  3*(2*m*(lanes m u-u)+(m-1-u)*(m-u)+m*u-u*(u+1)/2)

variable {m u : ℝ}

theorem exact_load (hn : lanes m u ≠ 0) :
    load m u = lanes m u * width m u := by
  unfold load width tail
  field_simp
  unfold lanes
  ring

theorem sharp_identity (hn : lanes m u ≠ 0) (hw : width m u ≠ 0) :
    load m u * factor m u = 4*m*lanes m u := by
  rw [exact_load hn]
  unfold factor
  field_simp

theorem step_weights (hn : width m u ≠ 0)
    (hu : u + tail m u ≠ 0) (hr : m - u - tail m u ≠ 0) :
    let a := tail m u
    let D := width m u
    let p := 4*(u+a)/D
    p/(2*(u+a)) = 2/D ∧
    (1-p)*2/(3*(m-u-a)) = 2/D ∧
    p*a/(2*(u+a))+(1-p)*2*(1-a)/(3*(m-u-a)) = 2/D := by
  dsimp only
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    unfold width
    ring
  field_simp
  unfold width
  ring

theorem strict (hm : 2 ≤ m) (lo : 2*m-1 ≤ 3*u) (hi : 3*u ≤ 2*m+1) :
    factor m u < 12/11 := by
  have hn : 0 < lanes m u := by unfold lanes; linarith
  have hu : 0 < u := by linarith
  have ht : 0 ≤ tail m u := by
    exact div_nonneg (mul_nonneg hu.le (by linarith)) (by linarith)
  have hw : 0 < width m u := by unfold width; linarith
  have h0 : 0 < (3*u - 2*m)+3*tail m u := by
    unfold tail
    field_simp
    have d : 0 ≤ (3*u-2*m+1)^2 := sq_nonneg _
    have du : 0 ≤ (3*u-2*m+1)*u := mul_nonneg (by linarith) hu.le
    unfold lanes
    nlinarith
  unfold factor
  rw [div_lt_div_iff₀ hw (by norm_num : (0:ℝ)<11)]
  unfold width
  linarith

theorem marginal_bounds (hm : 2 ≤ m) (hu : 0 < u)
    (lo : 2*m-1 ≤ 3*u) (hi : 3*u ≤ 2*m+1) (fit : m ≤ 2*u) (endpt : u+1 ≤ m) :
    let L := 2*u-m+1
    let t := m-u-1
    let r := t*(lanes m u-1)/(m*L)
    0 ≤ r ∧ r < 1 ∧
    3*(t*(t+1) + m*r*L) = m*(2*t+2*r*L) ∧
    u+L*(1-r)/2 ≤ 2*L := by
  dsimp only
  have hm' : 0 < m := by linarith
  have hl : 0 < 2*u-m+1 := by linarith only [fit]
  have eq : (2*u-m+1)*(1-(m-u-1)*(lanes m u-1)/(m*(2*u-m+1))) =
      u*(3*u-2*m+3)/m := by
    field_simp
    unfold lanes
    ring
  refine ⟨?_,?_,?_,?_⟩
  · exact div_nonneg (mul_nonneg (by linarith) (by unfold lanes; linarith)) (mul_pos hm' hl).le
  · exact (div_lt_iff₀ (mul_pos hm' hl)).mpr (by
      unfold lanes
      nlinarith [mul_pos hu (show 0<3*u-2*m+3 by linarith)])
  · have prod := div_mul_cancel₀ ((m-u-1)*(lanes m u-1)) (mul_pos hm' hl).ne'
    unfold lanes at *
    linear_combination prod
  rw [eq]
  have lt : u*(3*u-2*m+3)/m ≤ 3*u-2*m+3 :=
    (div_le_iff₀ hm').mpr (by nlinarith [mul_nonneg (show 0≤m-u by linarith) (show 0≤3*u-2*m+3 by linarith)])
  linarith

/-- The probability weights needed in the rounding proof. -/
theorem center_mean (hn : lanes m u ≠ 0) :
    3*(u*(u-1)/2+u*tail m u) = (m-1)*(u+tail m u) := by
  unfold tail
  field_simp
  unfold lanes
  ring

theorem tail_bounds (hm : 2 ≤ m) (hu : 0 < u)
    (lo : 2*m-1 ≤ 3*u) (hi : 3*u ≤ 2*m+1) :
    0 ≤ tail m u ∧ tail m u < 1 := by
  have hn : 0 < lanes m u := by unfold lanes;linarith only [lo,hm]
  unfold tail
  refine ⟨div_nonneg (mul_nonneg hu.le (by linarith)) (by linarith),?_⟩
  apply (div_lt_iff₀ (show 0<2*lanes m u by linarith)).mpr
  unfold lanes
  nlinarith [mul_nonneg hu.le (show 0 ≤ 3*u-2*m+1 by linarith)]

end
end Extensions.Mesh
