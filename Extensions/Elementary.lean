import Extensions.RefinedAlphabet

/-! A self-contained elementary estimate for the second prime-power window.
All floors are ordinary natural division. The two periodic inequalities and
the finite cover are checked by the kernel without native computation. -/

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
namespace Extensions.Elementary
noncomputable section

private def L (n : ℕ) : ℝ := ∑ k ∈ Ioc 0 n, Real.log k
private def mainTerm (x : ℝ) : ℝ := x * Real.log x - x
private def W (n : ℕ) (g : ℕ → ℝ) : ℝ := ∑ k ∈ Ioc 0 n, Λ k * g (n/k)

private lemma fac_identity (n m : ℕ) (hm : m ≤ n) :
    L m = ∑ k ∈ Ioc 0 n, Λ k * ((m/k : ℕ) : ℝ) := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    have step : L (m+1) = L m + Real.log (m+1 : ℕ) := sum_Ioc_succ_top (Nat.zero_le m) _
    have eq : (Ioc 0 n).filter (fun k => k ∣ m + 1) = (m+1).divisors := by
      ext k
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,Nat.succ_ne_zero m⟩
      intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos m),
        (Nat.le_of_dvd (Nat.succ_pos m) h.1).trans hm⟩,h.1⟩
    rw [step,ih (by omega),← vonMangoldt_sum,← eq,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [Nat.succ_div]
    split <;> simp [mul_add]

private lemma fac_W (n d : ℕ) : L (n/d) = W n (fun t => ((t/d : ℕ) : ℝ)) := by
  rw [fac_identity n (n/d) (Nat.div_le_self _ _)]
  unfold W
  exact sum_congr rfl fun k _ => by simp [Nat.div_div_eq_div_mul, Nat.mul_comm d k]

private def mark (d t : ℕ) : ℝ := if d ≤ t then 1 else 0

private lemma psi_W (n d : ℕ) (hd : 0 < d) :
    ψ ((n/d : ℕ) : ℝ) = W n (mark d) := by
  have eq : Ioc 0 (n/d) = (Ioc 0 n).filter (fun k => d ≤ n/k) := by
    ext k
    simp only [mem_filter,mem_Ioc]
    constructor
    · intro h
      exact ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,(Nat.le_div_iff_mul_le h.1).mpr
        (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h.2)⟩
    intro h
    exact ⟨h.1.1,(Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le h.1.1).mp h.2)⟩
  simp [Chebyshev.psi,Nat.floor_natCast,eq,sum_filter,W,mark,mul_ite]

private lemma advance (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*Real.log a ≤ mainTerm b - mainTerm a ∧
     mainTerm b - mainTerm a ≤ (b-a)*Real.log b := by
  have hb := ha.trans_le hab
  have dom (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      y*(Real.log x - Real.log y) ≤ x-y := by
    have le := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at le
    have mul := mul_le_mul_of_nonneg_left le hy.le
    rw [mul_sub y (x/y),mul_div_cancel₀ _ hy.ne',mul_one] at mul
    exact mul
  unfold mainTerm
  constructor <;> linarith [dom a b ha hb,dom b a hb ha]

private lemma L_error (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ L m - mainTerm m ∧ L m - mainTerm m ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp [L,mainTerm]
  | succ m hm ih =>
    have step : L (m+1) = L m + Real.log (m+1 : ℕ) := sum_Ioc_succ_top (Nat.zero_le m) _
    obtain ⟨a,b⟩ := advance m (m+1) (by exact_mod_cast hm) (by linarith)
    rw [step,Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

private def remB (N : ℕ) := 1 + Real.log ((N : ℝ)+1)

private lemma rem_pos (N : ℕ) : 1 ≤ remB N := by
  unfold remB
  exact le_add_of_nonneg_right (Real.log_nonneg (by simp))

private lemma real_error {N m : ℕ} {x : ℝ} (h : (m:ℝ) ≤ x)
    (lt : x < m+1) (le : x ≤ (N:ℝ)+1) : |L m - mainTerm x| ≤ remB N := by
  have hn := rem_pos N
  by_cases z : m = 0
  · subst m
    norm_num at h lt
    by_cases hz : x = 0
    · simpa [hz,L,mainTerm] using (show (0:ℝ) ≤ remB N by linarith)
    obtain ⟨_,b⟩ := advance x 1 (lt_of_le_of_ne h (Ne.symm hz)) lt.le
    have low := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
    rw [Real.log_div one_ne_zero hz,Real.log_one] at low
    have prod := mul_le_mul_of_nonneg_left low h
    rw [mul_sub x (1/x),mul_div_cancel₀ _ hz,mul_one] at prod
    have neg := mul_nonpos_of_nonneg_of_nonpos h (Real.log_nonpos h lt.le)
    simp [mainTerm] at b
    rw [abs_le]
    simp [mainTerm,L]
    constructor <;> linarith
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr z
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have xm := hpos.trans_le h
  have ml := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have xl := Real.log_le_log hpos h
  have tl := Real.log_le_log xm le
  have a := L_error m hm
  have b := advance m x hpos h
  have b1 := mul_nonneg (sub_nonneg.mpr h) ml
  have b2 := mul_le_mul_of_nonneg_right
    (show x - m ≤ 1 by linarith) (ml.trans xl)
  unfold remB
  rw [abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

private lemma fac_error {n N : ℕ} (hn : n ≤ N) (d : ℕ) (hd : 0 < d) :
    |L (n/d) - (mainTerm n / d - n*Real.log d/d)| ≤ remB N := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : ((n/d:ℕ) : ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
  have lt : (n:ℝ)/d < (n/d:ℕ)+1 := by
    apply (div_lt_iff₀ hd').mpr
    have b : n < (n/d+1)*d := by
      rw [Nat.add_mul,one_mul,Nat.mul_comm]
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      omega
    exact_mod_cast b
  have le : (n:ℝ)/d ≤ (N:ℝ)+1 := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_self (by positivity) h1).trans (by exact_mod_cast (show n ≤ N+1 by omega))
  have eq : mainTerm n / d - n*Real.log d/d = mainTerm ((n:ℝ)/d) := by
    by_cases nz : n = 0
    · simp [nz,mainTerm]
    unfold mainTerm
    rw [Real.log_div (by positivity) hd'.ne']
    ring
  rw [eq]
  exact real_error h lt le


private def kappa : ℝ :=
  (146*Real.log 2+99*Real.log 3+65*Real.log 5+42*Real.log 7)/210

set_option exponentiation.threshold 800 in
private lemma kappa_near : 1.887 ≤ kappa ∧ kappa ≤ 1.8873 := by
  let a : ℝ := 2^146 * 3^99 * 5^65 * 7^42
  let b : ℝ := 2^572
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h : a/b < 0.839 := by unfold a b; norm_num
  have g : b/a < 1.194 := by unfold a b; norm_num
  have up := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have dn := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have eq : Real.log a = 210*kappa := by
    unfold a kappa
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    norm_num
    ring
  have eb : Real.log b = 572*Real.log 2 := by
    unfold b
    rw [Real.log_pow]
    norm_num
  rw [Real.log_div ha.ne' hb.ne',eq,eb] at up
  rw [Real.log_div hb.ne' ha.ne',eq,eb] at dn
  have hi := up.trans_lt (show a/b - 1 < 0.839 - 1 from by gcongr)
  have lo := dn.trans_lt (show b/a - 1 < 1.194 - 1 from by gcongr)
  constructor <;> linarith only [hi,lo,Real.log_two_lt_d9,Real.log_two_gt_d9]

def kernel (t : ℕ) : ℤ :=
    2*((t / 1 : ℕ) : ℤ) - 2*((t / 2 : ℕ) : ℤ) - 2*((t / 3 : ℕ) : ℤ) - 2*((t / 5 : ℕ) : ℤ)
     + ((t / 6 : ℕ) : ℤ) - 2*((t / 7 : ℕ) : ℤ) + ((t / 10 : ℕ) : ℤ) + ((t / 14 : ℕ) : ℤ)
     + ((t / 21 : ℕ) : ℤ) - ((t / 42 : ℕ) : ℤ) - ((t / 70 : ℕ) : ℤ) + ((t / 210 : ℕ) : ℤ)

def low (t : ℕ) : ℤ :=
    kernel t + (if 6 ≤ t then 1 else 0) - (if 11 ≤ t then 1 else 0) - (if 13 ≤ t then 1 else 0)
     + (if 14 ≤ t then 1 else 0) - (if 19 ≤ t then 1 else 0)

def high (t : ℕ) : ℤ :=
    kernel t + (if 6 ≤ t then 1 else 0) + (if 10 ≤ t then 1 else 0) - (if 11 ≤ t then 1 else 0)
     - (if 13 ≤ t then 1 else 0) + 2*(if 15 ≤ t then 1 else 0) - (if 17 ≤ t then 1 else 0)
     - (if 23 ≤ t then 1 else 0) + (if 28 ≤ t then 1 else 0) + (if 36 ≤ t then 1 else 0)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma kernel_small : ∀ i : Fin 210, 0 ≤ kernel i.val ∧ kernel i.val ≤ 3 := by
  decide +kernel

private lemma kernel_range (t : ℕ) : 0 ≤ kernel t ∧ kernel t ≤ 3 := by
  have cycle (m : ℕ) : kernel (m+210) = kernel m := by
    unfold kernel
    omega
  by_cases sm : t < 210
  · exact kernel_small ⟨t,sm⟩
  have e : t - 210 + 210 = t := by omega
  rw [← e,cycle]
  exact kernel_range (t - 210)
termination_by t
decreasing_by omega

/-- Two pointwise certificates on the same modulus. -/
theorem floor_bounds (t : ℕ) (ht : 0 < t) : low t ≤ 2 ∧ 2 ≤ high t := by
  by_cases small : t < 36
  · have cases : ∀ i : Fin 36, 0 < i.val → low i.val ≤ 2 ∧ 2 ≤ high i.val := by
      decide +kernel
    exact cases ⟨t,small⟩ ht
  have b := kernel_range t
  unfold low high
  simp only [if_pos (show 6 ≤ t by omega),
    if_pos (show 11 ≤ t by omega),
    if_pos (show 13 ≤ t by omega),
    if_pos (show 14 ≤ t by omega),
    if_pos (show 19 ≤ t by omega),
    if_pos (show 10 ≤ t by omega),
    if_pos (show 15 ≤ t by omega),
    if_pos (show 17 ≤ t by omega),
    if_pos (show 23 ≤ t by omega),
    if_pos (show 28 ≤ t by omega),
    if_pos (show 36 ≤ t by omega)]
  omega

private def total (n : ℕ) : ℝ :=
    2*L (n/1) - 2*L (n/2) - 2*L (n/3) - 2*L (n/5)
     + L (n/6) - 2*L (n/7) + L (n/10) + L (n/14)
     + L (n/21) - L (n/42) - L (n/70) + L (n/210)

private def correctionL (n : ℕ) : ℝ :=
    ψ ((n/6 : ℕ) : ℝ) - ψ ((n/11 : ℕ) : ℝ) - ψ ((n/13 : ℕ) : ℝ)
     + ψ ((n/14 : ℕ) : ℝ) - ψ ((n/19 : ℕ) : ℝ)

private def correctionU (n : ℕ) : ℝ :=
    ψ ((n/6 : ℕ) : ℝ) + ψ ((n/10 : ℕ) : ℝ) - ψ ((n/11 : ℕ) : ℝ)
     - ψ ((n/13 : ℕ) : ℝ) + 2*ψ ((n/15 : ℕ) : ℝ) - ψ ((n/17 : ℕ) : ℝ)
     - ψ ((n/23 : ℕ) : ℝ) + ψ ((n/28 : ℕ) : ℝ) + ψ ((n/36 : ℕ) : ℝ)

private lemma low_formula (n : ℕ) :
    W n (fun t => (low t : ℝ)) = total n + correctionL n := by
  unfold total correctionL
  simp only [fac_W, psi_W n 6 (by decide),
    psi_W n 11 (by decide),
    psi_W n 13 (by decide),
    psi_W n 14 (by decide),
    psi_W n 19 (by decide)]
  unfold W
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold low kernel
  unfold mark
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Int.cast_zero,Int.cast_one,apply_ite Int.cast]
  ring

private lemma high_formula (n : ℕ) :
    W n (fun t => (high t : ℝ)) = total n + correctionU n := by
  unfold total correctionU
  simp only [fac_W, psi_W n 6 (by decide),
    psi_W n 10 (by decide),
    psi_W n 11 (by decide),
    psi_W n 13 (by decide),
    psi_W n 15 (by decide),
    psi_W n 17 (by decide),
    psi_W n 23 (by decide),
    psi_W n 28 (by decide),
    psi_W n 36 (by decide)]
  unfold W
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold high kernel
  unfold mark
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Int.cast_zero,Int.cast_one,apply_ite Int.cast]
  ring

private lemma compare (n : ℕ) :
    total n + correctionL n ≤ 2*ψ n ∧ 2*ψ n ≤ total n + correctionU n := by
  rw [← low_formula, ← high_formula]
  unfold W Chebyshev.psi
  rw [Nat.floor_natCast,mul_sum]
  constructor
  · apply sum_le_sum
    intro k hk
    have q := (floor_bounds (n/k) (Nat.div_pos (mem_Ioc.mp hk).2 (mem_Ioc.mp hk).1)).1
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by dsimp only; exact_mod_cast q) vonMangoldt_nonneg
  apply sum_le_sum
  intro k hk
  have q := (floor_bounds (n/k) (Nat.div_pos (mem_Ioc.mp hk).2 (mem_Ioc.mp hk).1)).2
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by dsimp only; exact_mod_cast q) vonMangoldt_nonneg

set_option maxHeartbeats 1300000 in
private lemma total_estimate {n N : ℕ} (hn : n ≤ N) :
    1.887*n - 17*remB N ≤ total n ∧ total n ≤ 1.8873*n + 17*remB N := by
  have e210 : Real.log 210 = Real.log 10 + Real.log 21 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e70 : Real.log 70 = Real.log 10 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e42 : Real.log 42 = Real.log 6 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e21 : Real.log 21 = Real.log 3 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have est (d : ℕ) (hd : 0 < d) := abs_le.mp (fac_error hn d hd)
  have v1 := est 1 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v1
  have v2 := est 2 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v2
  have v3 := est 3 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v3
  have v5 := est 5 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v5
  have v6 := est 6 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v6
  have v7 := est 7 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v7
  have v10 := est 10 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v10
  have v14 := est 14 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v14
  have v21 := est 21 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v21
  have v42 := est 42 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v42
  have v70 := est 70 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v70
  have v210 := est 210 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one] at v210
  have lo := mul_le_mul_of_nonneg_right kappa_near.1 (Nat.cast_nonneg (α := ℝ) n)
  have hi := mul_le_mul_of_nonneg_right kappa_near.2 (Nat.cast_nonneg (α := ℝ) n)
  unfold kappa at lo hi
  rw [e210,e21,e10] at v210
  rw [e70,e10] at v70
  rw [e42,e6] at v42
  rw [e21] at v21
  rw [e14] at v14
  rw [e10] at v10
  rw [e6] at v6
  unfold total
  constructor
  · linarith only [lo,v1.1,v2.2,v3.2,v5.2,v6.1,v7.2,v10.1,v14.1,v21.1,v42.2,v70.2,v210.1]
  · linarith only [hi,v1.2,v2.1,v3.1,v5.1,v6.2,v7.1,v10.2,v14.2,v21.2,v42.1,v70.1,v210.2]

private def Bands (N : ℕ) (l u E : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → l*n - E*remB N ≤ ψ n ∧ ψ n ≤ u*n + E*remB N

private lemma start (N : ℕ) : Bands N 0 5.4 0 := by
  intro n _
  have lt : Real.log 4 + 4 ≤ 5.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have up := (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)).trans
    (mul_le_mul_of_nonneg_right lt (Nat.cast_nonneg n))
  simpa using And.intro (Chebyshev.psi_nonneg (n:ℝ)) up

private lemma rescale {n N : ℕ} {l u E : ℝ} (h : Bands N l u E) (hn : n ≤ N)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (ll : l ≤ 1) (d : ℕ) (hd : 0 < d) :
    l*n/d - (E+1)*remB N ≤ ψ ((n/d:ℕ) : ℝ) ∧
    ψ ((n/d:ℕ) : ℝ) ≤ u*n/d + (E+1)*remB N := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have lo : ((n/d:ℕ) : ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
  have lt : (n:ℝ)/d < (n/d:ℕ)+1 := by
    apply (div_lt_iff₀ hd').mpr
    have b : n < (n/d+1)*d := by
      rw [Nat.add_mul,one_mul,Nat.mul_comm]
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      omega
    exact_mod_cast b
  obtain ⟨a,b⟩ := h (n/d) ((Nat.div_le_self _ _).trans hn)
  have f := mul_le_mul_of_nonneg_left lt.le hl
  have g := mul_le_mul_of_nonneg_left lo hu
  rw [← mul_div_assoc] at f g
  constructor <;> linarith [rem_pos N]

set_option maxHeartbeats 2600000 in
private lemma improve {N : ℕ} {l u E l' u' E' : ℝ} (h : Bands N l u E)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (ll : l ≤ 1) (hE : 0 ≤ E)
    (lo : 2*l' ≤ 1.887 + l/6 - u/11 - u/13 + l/14 - u/19)
    (hi : 1.8873 + u/6 + u/10 - l/11 - l/13 + 2*u/15 - l/17 - l/23 + u/28 + u/36 ≤ 2*u')
    (err : 5*E+14 ≤ E') : Bands N l' u' E' := by
  intro n hn
  have scale := rescale h hn hl hu ll
  have errors := mul_le_mul_of_nonneg_right err (show 0 ≤ remB N by linarith [rem_pos N])
  have t := total_estimate hn
  have c := compare n
  unfold correctionL correctionU at c
  have l'bound := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℝ) n)
  have u'bound := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) n)
  have pos := mul_nonneg hE (show 0 ≤ remB N by linarith [rem_pos N])
  have nn := rem_pos N
  have q6 := scale 6 (by decide)
  norm_num only [Nat.cast_ofNat] at q6
  have q11 := scale 11 (by decide)
  norm_num only [Nat.cast_ofNat] at q11
  have q13 := scale 13 (by decide)
  norm_num only [Nat.cast_ofNat] at q13
  have q14 := scale 14 (by decide)
  norm_num only [Nat.cast_ofNat] at q14
  have q19 := scale 19 (by decide)
  norm_num only [Nat.cast_ofNat] at q19
  have q10 := scale 10 (by decide)
  norm_num only [Nat.cast_ofNat] at q10
  have q15 := scale 15 (by decide)
  norm_num only [Nat.cast_ofNat] at q15
  have q17 := scale 17 (by decide)
  norm_num only [Nat.cast_ofNat] at q17
  have q23 := scale 23 (by decide)
  norm_num only [Nat.cast_ofNat] at q23
  have q28 := scale 28 (by decide)
  norm_num only [Nat.cast_ofNat] at q28
  have q36 := scale 36 (by decide)
  norm_num only [Nat.cast_ofNat] at q36
  constructor
  · linarith only [errors,t.1,c.1,l'bound,pos,nn,q6.1,q11.2,q13.2,q14.1,q19.2]
  · linarith only [errors,t.2,c.2,u'bound,pos,nn,q6.2,q10.2,q11.1,q13.1,
      q15.2,q17.1,q23.1,q28.2,q36.2]

private lemma six_rounds (N : ℕ) : Bands N 0.9361 1.0666 54684 := by
  have b0 := start N
  have b1 : Bands N 0.3482 2.1951 14 := by apply improve b0 <;> norm_num
  have b2 : Bands N 0.7429 1.4054 84 := by apply improve b1 <;> norm_num
  have b3 : Bands N 0.877 1.1691 434 := by apply improve b2 <;> norm_num
  have b4 : Bands N 0.919 1.0962 2184 := by apply improve b3 <;> norm_num
  have b5 : Bands N 0.932 1.0736 10934 := by apply improve b4 <;> norm_num
  have b6 : Bands N 0.9361 1.0666 54684 := by apply improve b5 <;> norm_num
  exact b6

/-- Explicit elementary enclosure with a uniform logarithmic remainder. -/
theorem psi_interval (n : ℕ) :
    0.9361*n - 54684*(1+Real.log (n+1)) ≤ ψ n ∧
    ψ n ≤ 1.0666*n + 54684*(1+Real.log (n+1)) :=
  six_rounds n n le_rfl

private lemma small_rem {x y : ℕ} (h : 268435456 ≤ x) (hi : y ≤ 2*x) :
    remB y ≤ (x:ℝ)/12000000 := by
  have one : 0 < (y:ℝ) + 1 := by positivity
  have a := Real.log_le_sub_one_of_pos
    (div_pos one (show 0 < (2:ℝ)^29 by positivity))
  rw [Real.log_div one.ne' (by positivity),Real.log_pow] at a
  norm_num at a
  have xh : (268435456:ℝ) ≤ x := by exact_mod_cast h
  have yh : (y:ℝ) ≤ 2*x := by exact_mod_cast hi
  unfold remB
  linarith only [a,xh,yh,Real.log_two_lt_d9]

/-- Every sufficiently large integer has a prime power in the strict
23/20 window. The estimate uses no hypothesis on zeta zeros. -/
theorem elementary_window (x : ℕ) (h : 268435456 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ 20*q < 23*x := by
  let y := (23*x-1)/20
  have a : x ≤ y := by unfold y; omega
  have b : y ≤ 2*x := by unfold y; omega
  have c : 23*x ≤ 20*y+20 := by unfold y; omega
  have ar : (x:ℝ) ≤ y := by exact_mod_cast a
  have cr : 23*(x:ℝ) ≤ 20*y+20 := by exact_mod_cast c
  have xr : (268435456:ℝ) ≤ x := by exact_mod_cast h
  have dx := (six_rounds y x a).2
  have dy := (six_rounds y y le_rfl).1
  have cmp : ψ x < ψ y := by linarith only [dx,dy,xr,cr,small_rem h b]
  obtain ⟨q,hq,lo,hi⟩ := Alphabets.jump x y (Nat.cast_nonneg x) ar cmp
  have le : q ≤ y := by exact_mod_cast hi
  refine ⟨q,hq,by exact_mod_cast lo,?_⟩
  unfold y at le
  omega

private def tests (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => ((p % (k+2) != 0) || (p == k+2)) && tests p k

private lemma tests_spec (p n : ℕ) (h : tests p n = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ n+1 → d ≠ p → ¬ d ∣ p := by
  induction n with
  | zero => intro d h1 h2; omega
  | succ k ih =>
    simp only [tests,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
    intro d h1 h2 ne
    rcases eq_or_lt_of_le h2 with he|hl
    · subst d
      exact fun he => (h.1.resolve_right (Ne.symm ne)) (Nat.mod_eq_zero_of_dvd he)
    exact ih h.2 d h1 (by omega) ne

private lemma checked_prime (p : ℕ) (hp : 2 ≤ p) (le : p < 144^2)
    (test : tests p 142 = true) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  have sm : p.sqrt < 144 := Nat.sqrt_lt.mpr (by simpa [pow_two] using le)
  have lt : p.sqrt < p := Nat.sqrt_lt_self hp
  exact ⟨hp,fun d hd hl => tests_spec p 142 test d hd (by omega) (by omega)⟩

private def covers (x : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (268435456 ≤ x)
  | (p,k)::tail =>
    (decide (2 ≤ p ∧ p < 144^2 ∧ 0 < k ∧ x ≤ p^k ∧ 20*p^k < 23*x) && tests p 142) &&
      covers (p^k+1) tail

private lemma covers_spec {x y : ℕ} {l : List (ℕ × ℕ)} (h : covers x l = true)
    (lo : x ≤ y) (hi : y < 268435456) :
    ∃ q : ℕ, IsPrimePow q ∧ y ≤ q ∧ 20*q < 23*y := by
  induction l generalizing x with
  | nil =>
    simp only [covers,decide_eq_true_eq] at h
    omega
  | cons a t ih =>
    obtain ⟨p,k⟩ := a
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,le,hk,_,ratio⟩,test⟩,tail⟩ := h
    rcases le_or_gt y (p^k) with hy|hy
    · exact ⟨p^k,(isPrimePow_nat_iff _).mpr ⟨p,k,checked_prime p hp le test,hk,rfl⟩,hy,by omega⟩
    exact ih tail hy

private def schedule : List (ℕ × ℕ) :=
  [(1171,1), (11,3), (1531,1), (1759,1), (2017,1), (2311,1), (2657,1),
   (3049,1), (3499,1), (4021,1), (4621,1), (5309,1), (6101,1), (7013,1),
   (8059,1), (9257,1), (10639,1), (12227,1), (14057,1), (16141,1), (18553,1),
   (19997,1), (151,2), (157,2), (167,2), (179,2), (191,2), (199,2),
   (211,2), (37,3), (241,2), (257,2), (271,2), (17,4), (307,2),
   (47,3), (7,6), (367,2), (389,2), (409,2), (433,2), (463,2),
   (491,2), (523,2), (557,2), (593,2), (631,2), (673,2), (719,2),
   (769,2), (823,2), (881,2), (941,2), (1009,2), (1069,2), (109,3),
   (1217,2), (1303,2), (1381,2), (1471,2), (19,5), (41,4), (1801,2),
   (1931,2), (2069,2), (2213,2), (2371,2), (2539,2), (2719,2), (2909,2),
   (3119,2), (3343,2), (3583,2), (3833,2), (4099,2), (4391,2), (4703,2),
   (71,4), (5399,2), (5783,2), (6199,2), (6637,2), (7109,2), (7621,2),
   (8171,2), (8761,2), (9391,2), (10069,2), (10789,2), (11551,2), (12379,2),
   (13267,2), (587,3), (15241,2), (16339,2), (17519,2)]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private lemma schedule_ok : covers 1024 schedule = true := by
  decide +kernel

/-- The strict second bound, including all intermediate sizes. -/
theorem short_interval (x : ℕ) (hx : 2 ≤ x) (h6 : x ≠ 6) (h20 : x ≠ 20) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 20*q < 23*x := by
  rcases lt_or_ge x 1024 with sm|lo
  · exact Alphabets.short_cover x hx h6 h20 sm
  rcases lt_or_ge x 268435456 with mid|big
  · exact covers_spec schedule_ok lo mid
  obtain ⟨q,hq,a,b⟩ := elementary_window x big
  exact ⟨q,hq,a.le,b⟩

/-- An elementary field generator with both factors, in a single statement. -/
theorem generator (n : ℕ) (hn : 3 ≤ n) :
    ∃ q : ℕ, IsPrimePow q ∧ n - 1 ≤ q ∧ 6*q ≤ 7*(n-1) ∧
      (n ≠ 7 → 20*q ≤ 23*(n-1)) ∧ Arrays.Tight n q := by
  by_cases h : n = 7
  · subst n
    have pq : IsPrimePow (7:ℕ) := (isPrimePow_nat_iff _).mpr ⟨7,1,by decide,by decide,rfl⟩
    exact ⟨7,pq,by decide,by decide,by simp,Arrays.of_prime_power pq (by decide)⟩
  by_cases h21 : n = 21
  · subst n
    have pq : IsPrimePow (23:ℕ) := (isPrimePow_nat_iff _).mpr ⟨23,1,by decide,by decide,rfl⟩
    exact ⟨23,pq,by decide,by decide,fun _ => by decide,Arrays.of_prime_power pq (by decide)⟩
  obtain ⟨q,hq,a,b⟩ := short_interval (n-1) (by omega) (by omega) (by omega)
  exact ⟨q,hq,a,by omega,fun _ => b.le,Arrays.of_prime_power hq (by omega)⟩

end
end Extensions.Elementary
