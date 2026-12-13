import Extensions.Potential

/-! A rank-only modulus threshold and common loss accounting.
The spectral data in threshold are explicit hypotheses. -/
namespace Extensions.Windows
open Finset Real Pruning
noncomputable section

private lemma parameters (M a r z : ℝ) (hm : 0 < M) (ha : 1 ≤ a)
    (hr : 0 ≤ r) (hz : 1 < z) (root : (r+1)*(z-1)^2=1)
    (threshold : r*log a+(r+1)*log z ≤ log M) :
    0 ≤ intercept M z ∧ r * log (M*a) ≤ Pruning.slope z * r + (r+1)*intercept M z := by
  have ap : 0 < a := by linarith
  have zp : 0 < z := by linarith
  have d := sub_pos.mpr hz
  have lg : 0 ≤ log z := log_nonneg hz.le
  have key : Pruning.slope z * (z-1)^2 ≤ log z := by
    have u := log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [log_inv] at u
    have id : Pruning.slope z*(z-1)^2 = (1-z⁻¹)/2 := by
      unfold Pruning.slope
      field_simp
    rw [id]
    linarith
  have id : (r+1)*(2*z-z^2) = r := by linarith
  have id' : (r+1)*(Pruning.slope z * (z-1)^2) = Pruning.slope z := by
    rw [mul_left_comm,root,mul_one]
  have sk : Pruning.slope z ≤ (r+1)*log z :=
    le_trans id'.symm.le (mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ r+1))
  have bz : (r+1)*intercept M z = (r+1)*(log M-log z) - Pruning.slope z*r := by
    unfold intercept
    rw [Real.log_div hm.ne' zp.ne',mul_sub,mul_left_comm _ (Pruning.slope z),id]
  have hs : Pruning.slope z*r ≤ (r+1)*((r+1)*log z-log z) := by
    nlinarith only [mul_le_mul_of_nonneg_right sk hr]
  constructor
  · have u : (r+1)*log z ≤ log M := by
      linarith only [threshold,mul_nonneg hr (log_nonneg ha)]
    have b : 0 ≤ (r+1)*intercept M z := by
      rw [bz]
      exact sub_nonneg.mpr (hs.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub u le_rfl) (by linarith)))
    exact nonneg_of_mul_nonneg_right b (by linarith : 0 < r+1)
  · rw [bz, Real.log_mul hm.ne' ap.ne']
    linarith

/-- For any matrix satisfying the spectral product and Schur bounds,
a modulus at least a^R z^(R+1), z = 1 + 1/sqrt(R+1), eliminates the
gain beyond R. There is no dependence on the order of the matrix. -/
theorem threshold {I : Type*} [Fintype I] (x : I → ℝ)
    (M a z gain : ℝ) (R : ℕ) (hm : 0 < M) (ha : 1 ≤ a)
    (hz : 1 < z) (root : ((R:ℝ)+1)*(z-1)^2=1)
    (cut : a^R * z^(R+1) ≤ M) (hx : ∀ i, 0 < x i)
    (polynomial : (∑ i, log (M / x i)) ≤ R * log (M * a))
    (schur : gain ≤ ∑ i, (2 * x i - (x i)^2)) :
    gain ≤ R := by
  have ap : 0 < a := by linarith
  have zp : 0 < z := by linarith
  by_cases small : Fintype.card I ≤ R
  · have u : ∀ i, 2*x i-(x i)^2 ≤ 1 := fun i => by nlinarith [sq_nonneg (x i-1)]
    have v := schur.trans (sum_le_sum (fun i _ => u i))
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at v
    exact v.trans (by exact_mod_cast small)
  have n : (R:ℝ)+1 ≤ Fintype.card I := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge small)
  have l := Real.log_le_log (by positivity) cut
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_add,Nat.cast_one] at l
  obtain ⟨hb,cap⟩ := parameters M a R z hm ha (by positivity) hz root l
  have cp : 0 < Pruning.slope z := by
    have := sub_pos.mpr hz
    unfold Pruning.slope
    positivity
  have u : ∀ i, Pruning.slope z * (2*x i-(x i)^2) + intercept M z ≤ log (M/x i) := by
    intro i
    exact (le_add_of_nonneg_right (mul_nonneg cp.le (sq_nonneg (x i-z)))).trans
      (contact_gain M z (x i) hm hz (hx i))
  have t := (sum_le_sum (s := Finset.univ) (fun i _ => u i)).trans (polynomial.trans cap)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at t
  exact schur.trans (le_of_mul_le_mul_left (le_of_add_le_add_right
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right n hb)).trans t)) cp)


/-- All flattenings have the same off-support loss. Budgeting that
loss once sharpens the remainder for nonflat cuts by half a log. -/
theorem shared_loss {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq Ω]
    (weight gain : Ω → ℝ) (tail : E → Finset Ω) (base share : E → ℝ)
    (score loss : ℝ) [DecidablePred (fun u => ∀ e, u ∉ tail e)]
    (hn : ∀ u, 0 ≤ gain u) (hw : ∀ u, gain u ≤ weight u)
    (hscore : score + loss ≤ ∑ u, gain u) (hl : 0 ≤ loss)
    (hb : ∑ e, share e ≤ 1)
    (bounds : ∀ e, (∑ u ∈ tail e, gain u) ≤ base e + share e * loss) :
    score ≤ (∑ u ∈ univ.filter (fun u => ∀ e, u ∉ tail e), weight u) + ∑ e, base e := by
  have upper := hscore.trans (joint_tail weight gain tail _ hn hw bounds)
  rw [sum_add_distrib,← sum_mul,← add_assoc] at upper
  exact le_of_add_le_add_right (upper.trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hb hl).trans_eq (one_mul loss))))

end
end Extensions.Windows
