import Extensions.Arrays
import Mathlib.Tactic.IntervalCases

/-! The second largest ratio in the prime-power alphabet bound.
A proposed refinement from Claude Fable, checked independently. -/

namespace Extensions.Alphabets
open Real
noncomputable section

private lemma rho_tiny (x : ℝ) (hx : 1024 ≤ x) : rho x < 3/43 := by
  refine (rho_anti 1024 x (by norm_num) hx).trans_lt ?_
  unfold rho
  have lp : Real.log 1024 ≤ 7 := by
    have u : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have sq := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1024)) lp 2
  rw [show Real.sqrt 1024 = 32 from (Real.sqrt_eq_iff_eq_sq (by norm_num)
    (by norm_num)).mpr (by norm_num)]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [sq, Real.pi_gt_d2])

set_option maxHeartbeats 2400000 in
/-- A second cover. The only omitted integers are six and twenty. -/
theorem short_cover (x : ℕ) (hx : 2 ≤ x) (h6 : x ≠ 6) (h20 : x ≠ 20) (hu : x < 1024) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 20*q < 23*x := by
  by_cases h2 : x ≤ 2
  · exact ⟨2, (isPrimePow_nat_iff _).mpr ⟨2,1,by norm_num,by decide,by decide⟩, h2, by omega⟩
  by_cases h3 : x ≤ 3
  · exact ⟨3, (isPrimePow_nat_iff _).mpr ⟨3,1,by norm_num,by decide,by decide⟩, h3, by omega⟩
  by_cases h4 : x ≤ 4
  · exact ⟨4, (isPrimePow_nat_iff _).mpr ⟨2,2,by norm_num,by decide,by decide⟩, h4, by omega⟩
  by_cases h5 : x ≤ 5
  · exact ⟨5, (isPrimePow_nat_iff _).mpr ⟨5,1,by norm_num,by decide,by decide⟩, h5, by omega⟩
  by_cases h8 : x ≤ 8
  · exact ⟨8, (isPrimePow_nat_iff _).mpr ⟨2,3,by norm_num,by decide,by decide⟩, h8, by omega⟩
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
  by_cases h81 : x ≤ 81
  · exact ⟨81, (isPrimePow_nat_iff _).mpr ⟨3,4,by norm_num,by decide,by decide⟩, h81, by omega⟩
  by_cases h89 : x ≤ 89
  · exact ⟨89, (isPrimePow_nat_iff _).mpr ⟨89,1,by norm_num,by decide,by decide⟩, h89, by omega⟩
  by_cases h103 : x ≤ 103
  · exact ⟨103, (isPrimePow_nat_iff _).mpr ⟨103,1,by norm_num,by decide,by decide⟩, h103, by omega⟩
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
  by_cases h229 : x ≤ 229
  · exact ⟨229, (isPrimePow_nat_iff _).mpr ⟨229,1,by norm_num,by decide,by decide⟩, h229, by omega⟩
  by_cases h263 : x ≤ 263
  · exact ⟨263, (isPrimePow_nat_iff _).mpr ⟨263,1,by norm_num,by decide,by decide⟩, h263, by omega⟩
  by_cases h293 : x ≤ 293
  · exact ⟨293, (isPrimePow_nat_iff _).mpr ⟨293,1,by norm_num,by decide,by decide⟩, h293, by omega⟩
  by_cases h337 : x ≤ 337
  · exact ⟨337, (isPrimePow_nat_iff _).mpr ⟨337,1,by norm_num,by decide,by decide⟩, h337, by omega⟩
  by_cases h383 : x ≤ 383
  · exact ⟨383, (isPrimePow_nat_iff _).mpr ⟨383,1,by norm_num,by decide,by decide⟩, h383, by omega⟩
  by_cases h439 : x ≤ 439
  · exact ⟨439, (isPrimePow_nat_iff _).mpr ⟨439,1,by norm_num,by decide,by decide⟩, h439, by omega⟩
  by_cases h503 : x ≤ 503
  · exact ⟨503, (isPrimePow_nat_iff _).mpr ⟨503,1,by norm_num,by decide,by decide⟩, h503, by omega⟩
  by_cases h577 : x ≤ 577
  · exact ⟨577, (isPrimePow_nat_iff _).mpr ⟨577,1,by norm_num,by decide,by decide⟩, h577, by omega⟩
  by_cases h661 : x ≤ 661
  · exact ⟨661, (isPrimePow_nat_iff _).mpr ⟨661,1,by norm_num,by decide,by decide⟩, h661, by omega⟩
  by_cases h761 : x ≤ 761
  · exact ⟨761, (isPrimePow_nat_iff _).mpr ⟨761,1,by norm_num,by decide,by decide⟩, h761, by omega⟩
  by_cases h863 : x ≤ 863
  · exact ⟨863, (isPrimePow_nat_iff _).mpr ⟨863,1,by norm_num,by decide,by decide⟩, h863, by omega⟩
  by_cases h991 : x ≤ 991
  · exact ⟨991, (isPrimePow_nat_iff _).mpr ⟨991,1,by norm_num,by decide,by decide⟩, h991, by omega⟩
  by_cases h1129 : x ≤ 1129
  · exact ⟨1129, (isPrimePow_nat_iff _).mpr ⟨1129,1,by norm_num,by decide,by decide⟩, h1129, by omega⟩
  omega

/-- Strict improvement over the second extremal value at all other sizes. -/
theorem below_second (hs : Schoenfeld) (x : ℕ) (hx : 2 ≤ x) (h6 : x ≠ 6) (h20 : x ≠ 20) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 20*q < 23*x := by
  rcases lt_or_ge x 1024 with hu|hu
  · exact short_cover x hx h6 h20 hu
  have hi : (1024:ℝ) ≤ x := by exact_mod_cast hu
  obtain ⟨q,hq,lo,up⟩ := calibrated hs x (by linarith)
  have sm := rho_tiny x hi
  have dn : 0 < 1 - rho x := by linarith
  have cmp : (q:ℝ) < (23*x)/20 := by
    refine up.trans_lt ((div_lt_iff₀ dn).mpr ?_)
    nlinarith only [mul_lt_mul_of_pos_left sm (show 0 < (x:ℝ) by linarith)]
  have out := (lt_div_iff₀ (by norm_num : (0:ℝ)<20)).mp cmp
  rw [mul_comm (q:ℝ)] at out
  exact ⟨q,hq,by exact_mod_cast lo.le,by exact_mod_cast out⟩

/-- The gap at twenty is genuine for the prime-power construction. -/
theorem twenty_tight (q : ℕ) (hq : IsPrimePow q) (h : 20 ≤ q) : 23 ≤ q := by
  by_contra! contra
  interval_cases q <;> revert hq <;> decide +kernel

/-- No assumption about linearity or the existence of a plane of order twenty
is needed for this upper bound. -/
theorem second_generator (hs : Schoenfeld) (n : ℕ) (hn : 3 ≤ n) (h7 : n ≠ 7) :
    ∃ q, IsPrimePow q ∧ n-1 ≤ q ∧ 20*q ≤ 23*(n-1) ∧ Arrays.Tight n q := by
  by_cases h20 : n-1 = 20
  · have good : IsPrimePow (23:ℕ) := (isPrimePow_nat_iff _).mpr
      ⟨23,1,by norm_num,by decide,by decide⟩
    exact ⟨23,good,by omega,by omega,Arrays.of_prime_power good (by omega)⟩
  obtain ⟨q,hq,lo,hi⟩ := below_second hs (n-1) (by omega) (by omega) h20
  exact ⟨q,hq,lo,hi.le,Arrays.of_prime_power hq (by omega)⟩

end
end Extensions.Alphabets
