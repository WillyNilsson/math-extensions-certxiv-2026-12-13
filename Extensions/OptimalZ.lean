import Extensions.Valuations

/-! Capacity and information variance for reciprocal-integer Z-channels.
The zero-cells convention uses Real.log 0 = 0 only with zero weight. -/
namespace Extensions.Entropy
noncomputable section

private lemma strict_charge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (ne : x ≠ y) :
    x * (info x - info y) < (y-x)/Real.log 2 := by
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero]
    exact div_pos hy two
  have b := Real.log_lt_sub_one_of_pos (div_pos hy h)
    (show y/x ≠ 1 from fun eq => ne ((div_eq_one_iff_eq h.ne').mp eq).symm)
  rw [Real.log_div hy.ne' h.ne'] at b
  have g := mul_lt_mul_of_pos_left b h
  rw [mul_sub x (y/x),mul_div_cancel₀ _ h.ne',mul_one] at g
  unfold info
  rw [← sub_div,← mul_div_assoc,div_lt_div_iff_of_pos_right two]
  linarith

/-- An equal-divergence input strictly maximizes the actual
three-cell mean, also against either deterministic input. -/
theorem z_dominates (a s w : ℝ) (ha : 0 < a) (hu : a < 1)
    (hs : 0 < s) (h1 : s ≤ 1) (hw : 0 ≤ w) (h2 : w ≤ 1)
    (equal : zMean a s = info (1-a*s)) (ne : w ≠ s) :
    zMean a w < zMean a s := by
  have low : 0 < 1-a*s := by nlinarith
  have low' : 0 < 1-a*w := by nlinarith
  have diff : 1-a*w ≠ 1-a*s :=
    fun e => ne (mul_left_cancel₀ ha.ne' (by linarith only [e]))
  have b := strict_charge _ _ low'.le low diff
  have c := mul_lt_mul_of_pos_left (strict_charge w s hw hs ne) ha
  have id : a*(info s-info (1-a*s)) - (1-a)*info (1-a) = 0 := by
    apply (mul_eq_zero.mp (show s * (a*(info s-info (1-a*s)) - (1-a)*info (1-a)) = 0 from
      by unfold zMean at equal; linarith only [equal])).resolve_left hs.ne'
  have r : (1-a*s-(1-a*w))/Real.log 2 + a*((s-w)/Real.log 2) = 0 := by ring
  rw [equal]
  unfold zMean
  linarith only [b,c,r,congrArg (fun t => w*t) id]

/-- At the explicit optimizer the first input row already has the
full mutual information. The other row then has the same divergence. -/
theorem z_balanced (k : ℕ) (hk : 2 ≤ k) :
    let a := 1/((k:ℝ)+1)
    zMean a (zWeight k) = info (1-a*zWeight k) := by
  have hz : 0 < (zNum k:ℝ) := by
    unfold zNum
    positivity
  have z : ((zNum k):ℝ) = ((k:ℝ)+1)^(k+1) + (k:ℝ)^k := by
    unfold zNum
    push_cast
    rfl
  have f : 1 - 1/((k:ℝ)+1) * zWeight k = ((k:ℝ)+1)^(k+1)/(zNum k:ℝ) := by
    unfold zWeight
    push_cast
    field_simp
    linarith only [z]
  dsimp only
  rw [(zFormula k hk).1,f]
  unfold info
  rw [Real.log_div (by positivity) hz.ne']
  push_cast
  ring

/-- Unique maximizer among all input probabilities in the unit interval. -/
theorem z_maximizer (k : ℕ) (hk : 2 ≤ k) :
    zWeight k ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ w ∈ Set.Icc (0:ℝ) 1, w ≠ zWeight k →
      zMean (1/((k:ℝ)+1)) w < zMean (1/((k:ℝ)+1)) (zWeight k) := by
  obtain ⟨hs,h1⟩ := zWeight_valid k hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha : 1/((k:ℝ)+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨⟨hs.le,h1.le⟩,fun w hw ne =>
    z_dominates _ _ _ (by positivity) ha hs h1.le hw.1 hw.2 (z_balanced k hk) ne⟩

/-- Channel capacity in bits for a one-sided success probability a. -/
def zCapacity (a : ℝ) := ⨆ w : Set.Icc (0:ℝ) 1, zMean a w

theorem z_capacity_eq (k : ℕ) (hk : 2 ≤ k) :
    zCapacity (1/((k:ℝ)+1)) = zMean (1/((k:ℝ)+1)) (zWeight k) := by
  let w : Set.Icc (0:ℝ) 1 := ⟨zWeight k,(z_maximizer k hk).1⟩
  let f := fun u : Set.Icc (0:ℝ) 1 => zMean (1/((k:ℝ)+1)) u
  have upper : ∀ u, f u ≤ f w := by
    intro u
    by_cases h : (u:ℝ) = zWeight k
    · change zMean _ u.val ≤ zMean _ (zWeight k)
      rw [h]
    exact ((z_maximizer k hk).2 u u.property h).le
  exact le_antisymm (ciSup_le upper) (le_ciSup (show BddAbove (Set.range f) from
    ⟨_,Set.forall_mem_range.mpr upper⟩) w)

/-- The capacity and the variance at the unique maximizing input are
algebraically independent, given the imported prime-logarithm family. -/
theorem optimal_z {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]
    (h : AlgebraicIndependent K primeLogs) (k : ℕ) (hk : 2 ≤ k) :
    let a := 1/((k:ℝ)+1)
    AlgebraicIndependent K (fun i : Bool => if i then (zVariance a (zWeight k) : ℂ)
      else (zCapacity a : ℂ)) := by
  dsimp only
  rw [z_capacity_eq k hk]
  exact reciprocal_z h k hk

end
end Extensions.Entropy
