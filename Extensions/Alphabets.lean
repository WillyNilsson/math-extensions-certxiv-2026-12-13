import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Prime

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
namespace Extensions.Alphabets
noncomputable section

/-- This is kept as an explicit proposition in the portable project.
The separate Lean 4.35 build can fill it with the original proof. -/
def Schoenfeld : Prop :=
  ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < √x * Real.log x ^ 2 / (8 * π)

/-- An increase of the second Chebyshev function supplies precisely the
kind of alphabet needed here. There is no need to remove higher powers. -/
theorem jump (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (h : ψ x < ψ y) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ (q : ℝ) ≤ y := by
  by_contra! no
  have sub : Ioc 0 ⌊x⌋₊ ⊆ Ioc 0 ⌊y⌋₊ := Ioc_subset_Ioc le_rfl (Nat.floor_mono hxy)
  apply ne_of_lt h
  unfold Chebyshev.psi
  apply sum_subset sub
  intro q hq hnot
  obtain ⟨pos,hy⟩ := mem_Ioc.mp hq
  have lt : ⌊x⌋₊ < q := lt_of_not_ge (fun hh => hnot (mem_Ioc.mpr ⟨pos,hh⟩))
  apply vonMangoldt_eq_zero_iff.mpr
  intro hp
  have bound : (q:ℝ) ≤ y := (Nat.cast_le.mpr hy).trans (Nat.floor_le (hx.trans hxy))
  exact (no q hp (Nat.lt_of_floor_lt lt)).not_ge bound

private lemma log_estimate (x : ℝ) (hx : 256 ≤ x) :
    Real.log x ≤ (139/100) * √(√x) := by
  have h : 0 < x := by linarith
  have h1 : (16:ℝ) ≤ √x := (Real.le_sqrt (by norm_num) h.le).mpr (by norm_num; linarith)
  have h2 : (4:ℝ) ≤ √(√x) :=
    (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr (by norm_num; linarith)
  have e := Real.log_le_sub_one_of_pos (show 0 < √(√x) / 4 from by positivity)
  have d : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 from by norm_num,Real.log_pow]
    norm_num
  rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt (Real.sqrt_nonneg _),
      Real.log_sqrt h.le,d] at e
  linarith only [e,h2,Real.log_two_lt_d9]

/-- From 256 onward the relative error in Schoenfeld's estimate is
strictly below 1/13. -/
theorem relative_error (x : ℝ) (hx : 256 ≤ x) :
    √x * Real.log x ^ 2 / (8 * π) < x / 13 := by
  have h : 0 < x := by linarith
  have l := Real.log_nonneg (show 1 ≤ x by linarith)
  have t := pow_le_pow_left₀ l (log_estimate x hx) 2
  rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)] at t
  have e := mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg x)
  apply (div_lt_iff₀ (by positivity : 0 < 8 * π)).mpr
  nlinarith only [e, Real.sq_sqrt h.le,
    mul_lt_mul_of_pos_left Real.pi_gt_d2 h, h]

theorem large_alphabet (hs : Schoenfeld) (x : ℝ) (hx : 256 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ 6*(q:ℝ) ≤ 7*x := by
  let y := (7*x)/6
  have hy : 256 ≤ y := by unfold y; linarith
  have xx := (hs x (by linarith)).trans (relative_error x hx)
  have yy := (hs y (by linarith)).trans (relative_error y hy)
  have hxy : ψ x < ψ y := by
    have d := (abs_lt.mp xx).2
    have e := (abs_lt.mp yy).1
    unfold y at *
    linarith
  obtain ⟨q,hq,h1,h2⟩ := jump x y (by linarith) (by unfold y; linarith) hxy
  exact ⟨q,hq,h1,by unfold y at h2; linarith⟩

set_option maxHeartbeats 1500000 in
/-- A finite interval cover, checked in the kernel without native computation. -/
theorem small_alphabet (x : ℕ) (hx : 2 ≤ x) (hu : x < 256) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 6*q ≤ 7*x := by
  by_cases h2 : x ≤ 2
  · exact ⟨2, (isPrimePow_nat_iff _).mpr ⟨2,1,by norm_num,by decide,by decide⟩, h2, by omega⟩
  by_cases h3 : x ≤ 3
  · exact ⟨3, (isPrimePow_nat_iff _).mpr ⟨3,1,by norm_num,by decide,by decide⟩, h3, by omega⟩
  by_cases h4 : x ≤ 4
  · exact ⟨4, (isPrimePow_nat_iff _).mpr ⟨2,2,by norm_num,by decide,by decide⟩, h4, by omega⟩
  by_cases h5 : x ≤ 5
  · exact ⟨5, (isPrimePow_nat_iff _).mpr ⟨5,1,by norm_num,by decide,by decide⟩, h5, by omega⟩
  by_cases h7 : x ≤ 7
  · exact ⟨7, (isPrimePow_nat_iff _).mpr ⟨7,1,by norm_num,by decide,by decide⟩, h7, by omega⟩
  by_cases h9 : x ≤ 9
  · exact ⟨9, (isPrimePow_nat_iff _).mpr ⟨3,2,by norm_num,by decide,by decide⟩, h9, by omega⟩
  by_cases h11 : x ≤ 11
  · exact ⟨11, (isPrimePow_nat_iff _).mpr ⟨11,1,by norm_num,by decide,by decide⟩, h11, by omega⟩
  by_cases h13 : x ≤ 13
  · exact ⟨13, (isPrimePow_nat_iff _).mpr ⟨13,1,by norm_num,by decide,by decide⟩, h13, by omega⟩
  by_cases h16 : x ≤ 16
  · exact ⟨16, (isPrimePow_nat_iff _).mpr ⟨2,4,by norm_num,by decide,by decide⟩, h16, by omega⟩
  by_cases h19 : x ≤ 19
  · exact ⟨19, (isPrimePow_nat_iff _).mpr ⟨19,1,by norm_num,by decide,by decide⟩, h19, by omega⟩
  by_cases h23 : x ≤ 23
  · exact ⟨23, (isPrimePow_nat_iff _).mpr ⟨23,1,by norm_num,by decide,by decide⟩, h23, by omega⟩
  by_cases h27 : x ≤ 27
  · exact ⟨27, (isPrimePow_nat_iff _).mpr ⟨3,3,by norm_num,by decide,by decide⟩, h27, by omega⟩
  by_cases h32 : x ≤ 32
  · exact ⟨32, (isPrimePow_nat_iff _).mpr ⟨2,5,by norm_num,by decide,by decide⟩, h32, by omega⟩
  by_cases h37 : x ≤ 37
  · exact ⟨37, (isPrimePow_nat_iff _).mpr ⟨37,1,by norm_num,by decide,by decide⟩, h37, by omega⟩
  by_cases h43 : x ≤ 43
  · exact ⟨43, (isPrimePow_nat_iff _).mpr ⟨43,1,by norm_num,by decide,by decide⟩, h43, by omega⟩
  by_cases h49 : x ≤ 49
  · exact ⟨49, (isPrimePow_nat_iff _).mpr ⟨7,2,by norm_num,by decide,by decide⟩, h49, by omega⟩
  by_cases h53 : x ≤ 53
  · exact ⟨53, (isPrimePow_nat_iff _).mpr ⟨53,1,by norm_num,by decide,by decide⟩, h53, by omega⟩
  by_cases h61 : x ≤ 61
  · exact ⟨61, (isPrimePow_nat_iff _).mpr ⟨61,1,by norm_num,by decide,by decide⟩, h61, by omega⟩
  by_cases h71 : x ≤ 71
  · exact ⟨71, (isPrimePow_nat_iff _).mpr ⟨71,1,by norm_num,by decide,by decide⟩, h71, by omega⟩
  by_cases h83 : x ≤ 83
  · exact ⟨83, (isPrimePow_nat_iff _).mpr ⟨83,1,by norm_num,by decide,by decide⟩, h83, by omega⟩
  by_cases h97 : x ≤ 97
  · exact ⟨97, (isPrimePow_nat_iff _).mpr ⟨97,1,by norm_num,by decide,by decide⟩, h97, by omega⟩
  by_cases h113 : x ≤ 113
  · exact ⟨113, (isPrimePow_nat_iff _).mpr ⟨113,1,by norm_num,by decide,by decide⟩, h113, by omega⟩
  by_cases h131 : x ≤ 131
  · exact ⟨131, (isPrimePow_nat_iff _).mpr ⟨131,1,by norm_num,by decide,by decide⟩, h131, by omega⟩
  by_cases h151 : x ≤ 151
  · exact ⟨151, (isPrimePow_nat_iff _).mpr ⟨151,1,by norm_num,by decide,by decide⟩, h151, by omega⟩
  by_cases h173 : x ≤ 173
  · exact ⟨173, (isPrimePow_nat_iff _).mpr ⟨173,1,by norm_num,by decide,by decide⟩, h173, by omega⟩
  by_cases h199 : x ≤ 199
  · exact ⟨199, (isPrimePow_nat_iff _).mpr ⟨199,1,by norm_num,by decide,by decide⟩, h199, by omega⟩
  by_cases h233 : x ≤ 233
  · exact ⟨233, (isPrimePow_nat_iff _).mpr ⟨233,1,by norm_num,by decide,by decide⟩, h233, by omega⟩
  exact ⟨271, (isPrimePow_nat_iff _).mpr ⟨271,1,by norm_num,by decide,by decide⟩, by omega, by omega⟩

/-- The extra alphabet size never exceeds one sixth of the benchmark. -/
theorem alphabet_bound (hs : Schoenfeld) (x : ℕ) (hx : 2 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 6*q ≤ 7*x := by
  rcases lt_or_ge x 256 with h|h
  · exact small_alphabet x hx h
  obtain ⟨q,hq,lo,hi⟩ := large_alphabet hs x (by exact_mod_cast h)
  exact ⟨q,hq,by exact_mod_cast lo.le,by exact_mod_cast hi⟩

/-- Equality in the worst-case ratio is forced for the prime-power choice. -/
theorem six_tight (q : ℕ) (hq : IsPrimePow q) (h : 6 ≤ q) : 7 ≤ q := by
  have no : ¬IsPrimePow (6:ℕ) := by decide
  by_contra! contra
  exact no ((show q = 6 by omega) ▸ hq)

/-- Relative width in the explicit prime-power window. -/
def rho (x : ℝ) : ℝ := Real.log x ^ 2 / (8 * π * √x)

private lemma rho_eq (x : ℝ) (hx : 0 < x) :
    rho x * x = √x * Real.log x ^ 2 / (8 * π) := by
  unfold rho
  have t := Real.sqrt_pos_of_pos hx
  field_simp
  rw [Real.sq_sqrt hx.le]

private lemma log_ge (x : ℝ) (hx : 256 ≤ x) : 4 ≤ Real.log x := by
  have h := Real.log_le_log (show (0:ℝ) < 2^8 by norm_num)
    (show (2:ℝ)^8 ≤ x by norm_num; linarith)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

/-- Monotonicity via the tangent-line inequality for log, with no calculus. -/
theorem rho_anti (x y : ℝ) (hx : 256 ≤ x) (hxy : x ≤ y) : rho y ≤ rho x := by
  have ax : 0 < x := by linarith
  have ay := ax.trans_le hxy
  have t := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos ax)
  let r := √(√y) / √(√x)
  have hr : 1 ≤ r := (one_le_div t).mpr (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy))
  have b := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
  have hlog : Real.log r = Real.log y / 4 - Real.log x / 4 := by
    unfold r
    rw [Real.log_div (by positivity) t.ne', Real.log_sqrt (Real.sqrt_nonneg _),
        Real.log_sqrt (Real.sqrt_nonneg _),Real.log_sqrt ax.le,Real.log_sqrt ay.le]
    ring
  have e : Real.log y ≤ r * Real.log x := by
    nlinarith only [b,hlog, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (log_ge x hx))]
  have e2 := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ y by linarith)) e 2
  have g : r^2 = √y / √x := by
    unfold r
    rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [mul_pow,g,div_mul_eq_mul_div] at e2
  have b' := (le_div_iff₀ (Real.sqrt_pos_of_pos ax)).mp e2
  unfold rho
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l := mul_le_mul_of_nonneg_left b' (show 0 ≤ 8*π by positivity)
  linarith only [l]

/-- Explicit decreasing overhead, with the input estimate identified. -/
theorem calibrated (hs : Schoenfeld) (x : ℝ) (hx : 256 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ (q : ℝ) ≤ x*(1+rho x)/(1-rho x) := by
  have ax : 0 < x := by linarith
  have n : 0 ≤ rho x := by unfold rho; positivity
  have sm : rho x < 1 / 13 := by
    apply lt_of_mul_lt_mul_right _ ax.le
    rw [rho_eq x ax]
    linarith only [relative_error x hx]
  have dn : 0 < 1 - rho x := by linarith
  let y := x*(1+rho x)/(1-rho x)
  have xy : x ≤ y := (le_div_iff₀ dn).mpr (by nlinarith only [mul_nonneg ax.le n])
  have e : y * (1-rho x) = x*(1+rho x) := div_mul_cancel₀ _ dn.ne'
  have l := (abs_lt.mp (hs x (by linarith))).2
  have u := (abs_lt.mp (hs y (by linarith))).1
  rw [← rho_eq x ax] at l
  rw [← rho_eq y (ax.trans_le xy)] at u
  have z := mul_le_mul_of_nonneg_right (rho_anti x y hx xy) (ax.le.trans xy)
  exact jump x y ax.le xy (by linarith only [l,u,z,e])

end
end Extensions.Alphabets
