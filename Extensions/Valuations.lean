import Extensions.Entropy
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-! A valuation minor supplies an explicit inverse for two normalized
log coordinates. The natural numbers need not be primes. -/
namespace Extensions.Entropy
open MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K]

private def logPolynomial (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Option Nat.Primes) K :=
  ∑ p ∈ n.primeFactors, C (n.factorization p : K) *
    if h : Nat.Prime p then X (some ⟨p,h⟩) else 0

private lemma log_eq [Algebra K ℂ] (n : ℕ) :
    aeval primeLogs (logPolynomial K n) = (Real.log (n:ℝ) : ℂ) := by
  rw [Real.log_nat_eq_sum_factorization n]
  unfold logPolynomial Finsupp.sum
  rw [map_sum,Complex.ofReal_sum,Nat.support_factorization]
  refine sum_congr rfl fun p hp => ?_
  have h := (Nat.mem_primeFactors.mp hp).1
  simp [dif_pos h,primeLogs,Option.elim]

private abbrev Poly (K : Type*) [Field K] := MvPolynomial (Option Bool) K

private def send (p j : ℕ) (u : Poly K) : Poly K :=
  if j = p then u else 0

private lemma at_single (n p : ℕ) (u : Poly K) :
    (∑ j ∈ n.primeFactors, C (n.factorization j : K) * send p j u) =
      C (n.factorization p : K) * u := by
  rw [Finset.sum_eq_single p]
  · simp [send]
  · intro j _ ne
    simp [send,ne]
  · intro hn
    have hz : n.factorization p = 0 := by
      by_contra hp
      exact hn (Finsupp.mem_support_iff.mpr hp)
    simp [hz]

private def specializeAt (p q : ℕ) (u v : Poly K)
    (j : Option Nat.Primes) : Poly K :=
  Option.elim j 0 fun t =>
    send 2 t.val (X none) + send p t.val u + send q t.val v

private lemma at_three (n p q : ℕ) (u v : Poly K) :
    aeval (specializeAt p q u v) (logPolynomial K n) =
      C (n.factorization 2 : K) * X none + C (n.factorization p : K) * u +
      C (n.factorization q : K) * v := by
  unfold logPolynomial
  rw [map_sum, ← at_single, ← at_single, ← at_single, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := (Nat.mem_primeFactors.mp hj).1
  simp [dif_pos h,specializeAt,Option.elim,mul_add]

/-- Difference of the two prime exponents in a log ratio. -/
def valuation (K : Type*) [Field K] (a b p : ℕ) : K :=
  (a.factorization p : K) - (b.factorization p : K)

private lemma at_ratio (a b p q : ℕ) (u v : Poly K) :
    aeval (specializeAt p q u v) (logPolynomial K a - logPolynomial K b) =
      C (valuation K a b 2) * X none + C (valuation K a b p) * u +
      C (valuation K a b q) * v := by
  rw [map_sub, at_three, at_three]
  unfold valuation
  simp only [map_sub]
  ring

/-- Two base-two logarithms of ratios of natural numbers. -/
def twoRatios (a b c d : ℕ) (i : Bool) : ℂ :=
  if i then ((Real.log c - Real.log d) / Real.log 2 : ℝ)
  else ((Real.log a - Real.log b) / Real.log 2 : ℝ)

def minor (K : Type*) [Field K] (a b c d p q : ℕ) : K :=
  valuation K a b p * valuation K c d q - valuation K a b q * valuation K c d p

private def coordinate : Option Nat.Primes := some ⟨2,by decide⟩

private lemma det_inv (A B D E : K) (h : A*E-B*D ≠ 0) (X Y : Poly K) :
    let u := C (A*E-B*D)⁻¹ * (C E*X-C B*Y)
    let v := C (A*E-B*D)⁻¹ * (C A*Y-C D*X)
    C A*u + C B*v = X ∧ C D*u + C E*v = Y := by
  let c : Poly K := C (A*E-B*D)⁻¹
  have one : c * (C A*C E-C B*C D) = (1:Poly K) := by
    unfold c
    rw [← map_mul,← map_mul,← map_sub,← map_mul,inv_mul_cancel₀ h,map_one]
  dsimp only
  constructor
  · calc
      _ = c * (C A*C E-C B*C D) * X := by unfold c; ring
      _ = _ := by rw [one,one_mul]
  · calc
      _ = c * (C A*C E-C B*C D) * Y := by unfold c; ring
      _ = _ := by rw [one,one_mul]

/-- A nonzero minor on two odd prime columns certifies independence.
The two integer ratios may share prime factors. -/
theorem rank_two [Algebra K ℂ] (h : AlgebraicIndependent K primeLogs)
    (a b c d p q : ℕ) (hp : p ≠ 2) (hq : q ≠ 2)
    (det : minor K a b c d p q ≠ 0) :
    AlgebraicIndependent K (twoRatios a b c d) := by
  let A := valuation K a b p
  let B := valuation K a b q
  let D := valuation K c d p
  let E := valuation K c d q
  let U : Poly K := X (some false) - C (valuation K a b 2)*X none
  let V : Poly K := X (some true) - C (valuation K c d 2)*X none
  let u := C (A*E-B*D)⁻¹ * (C E*U-C B*V)
  let v := C (A*E-B*D)⁻¹ * (C A*V-C D*U)
  let P : Option Bool → MvPolynomial (Option Nat.Primes) K
    | none => X coordinate
    | some false => logPolynomial K a - logPolynomial K b
    | some true => logPolynomial K c - logPolynomial K d
  have both : C A*u + C B*v = U ∧ C D*u + C E*v = V :=
    det_inv A B D E det U V
  have inv : ∀ i, aeval (specializeAt p q u v) (P i) = X i := by
    rintro (_|(_|_))
    · simp [P,coordinate,specializeAt,Option.elim,send,Ne.symm hp,Ne.symm hq]
    · change aeval _ (logPolynomial K a - logPolynomial K b) = _
      rw [at_ratio,add_assoc,both.1]
      unfold U
      ring
    · change aeval _ (logPolynomial K c - logPolynomial K d) = _
      rw [at_ratio,add_assoc,both.2]
      unfold V
      ring
  have alg := reparametrize primeLogs h P (specializeAt p q u v) inv
  convert! normalize _ alg using 1
  funext i
  cases i <;> simp [twoRatios,P,log_eq,coordinate,primeLogs,Option.elim]

private lemma coin_id (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    let N := (u : ℝ) + v
    let A := (Real.log N - Real.log u) / Real.log 2
    let B := (Real.log v - Real.log u) / Real.log 2
    mean (u/N) = A - v/N * B ∧ variance (u/N) = u*v/N^2 * B^2 := by
  have two : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  let m := (u:ℝ)+v
  have mn : m ≠ 0 := by unfold m; positivity
  have dif : 1 - u/m = v/m := by
    field_simp
    unfold m
    ring
  change mean (u/m) = _ ∧ variance (u/m) = _
  unfold variance mean info
  rw [dif,Real.log_div (by positivity) mn,Real.log_div (by positivity) mn]
  unfold m at *
  constructor <;> field_simp <;> ring

/-- A nonzero valuation minor on odd primes implies algebraic
independence of the actual information mean and variance in bits. -/
theorem coin_of_minor [Algebra K ℂ] [CharZero K] (h : AlgebraicIndependent K primeLogs)
    (u v p q : ℕ) (hu : 0 < u) (hv : 0 < v) (hp : p ≠ 2) (hq : q ≠ 2)
    (det : minor K (u+v) u v u p q ≠ 0) :
    AlgebraicIndependent K (pair ((u:ℝ)/(u+v))) := by
  have hi := rank_two h _ _ _ _ _ _ hp hq det
  have coeff : (u:K)*v/(u+v)^2 ≠ 0 := by
    have H : ((u:K)+v) ≠ 0 := by exact_mod_cast (show u+v ≠ 0 by omega)
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne'))
      (pow_ne_zero _ H)
  have tr := affine_power _ hi (0:K) (-((v:K)/(u+v))) _ coeff 2 (by decide)
  convert! tr using 1
  funext i
  have ids := coin_id u v hu hv
  unfold pair
  rw [ids.1,ids.2]
  cases i <;> simp [twoRatios]
  ring

/-- Include the fair coin in the exceptional set by allowing exponent zero. -/
def Exceptional (u v : ℕ) : Prop :=
  u = 1 ∧ ((∃ m : ℕ, v = 2^m) ∨ ∃ m : ℕ, 1+v = 2^m)

private def OddFactor (n : ℕ) : Prop :=
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ≠ 2

private lemma has_factor (n : ℕ) (hn : 0 < n) (h : ¬∃ m : ℕ, n = 2^m) :
    OddFactor n := by
  by_contra hf
  apply h
  refine ⟨n.factorization 2,?_⟩
  have prod := Nat.prod_factorization_pow_eq_self hn.ne'
  unfold Finsupp.prod at prod
  refine prod.symm.trans ?_
  rw [prod_eq_single 2]
  · intro j hj ne
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hj
    exact (hf ⟨j,prime,dvd,ne⟩).elim
  · intro out
    have hz : n.factorization 2 = 0 := by
      by_contra hp
      exact out (Finsupp.mem_support_iff.mpr hp)
    simp [hz]

private lemma odd_factor (n : ℕ) (hn : 1 < n) (h : ¬2 ∣ n) : OddFactor n := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact ⟨p,hp,dp,by intro eq; rw [eq] at dp; exact h dp⟩

private lemma choose_factors (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hc : Nat.Coprime u v)
    (h : ¬Exceptional u v) :
    (OddFactor (u+v) ∧ OddFactor v) ∨ (OddFactor (u+v) ∧ OddFactor u) ∨
      (OddFactor u ∧ OddFactor v) := by
  by_cases h1 : u = 1
  · subst u
    exact Or.inl ⟨has_factor _ (by omega) (fun d => h ⟨rfl,Or.inr d⟩),
      has_factor _ (by omega) (fun d => h ⟨rfl,Or.inl d⟩)⟩
  by_cases a : 2 ∣ u
  · have b : ¬2 ∣ v := by
      intro b
      have t := Nat.dvd_gcd a b
      rw [hc.gcd_eq_one] at t
      omega
    exact Or.inl ⟨odd_factor _ (by omega) (by omega),odd_factor _ (by omega) b⟩
  have hu' := odd_factor u (by omega) a
  by_cases b : 2 ∣ v
  · exact Or.inr (Or.inl ⟨odd_factor _ (by omega) (by omega),hu'⟩)
  exact Or.inr (Or.inr ⟨hu',odd_factor _ (by omega) b⟩)

private lemma zero_exponent {p n m : ℕ} (a : Nat.Prime p) (b : p ∣ n)
    (c : Nat.Coprime n m) : m.factorization p = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd fun d => ?_
  have f := Nat.dvd_gcd b d
  rw [c.gcd_eq_one] at f
  exact a.not_dvd_one f

variable [CharZero K]

private lemma nz_exponent {p n : ℕ} (a : Nat.Prime p) (b : p ∣ n) (c : 0 < n) :
    (n.factorization p : K) ≠ 0 := by
  exact_mod_cast (a.factorization_pos_of_dvd c.ne' b).ne'

/-- The nonexceptional direction of the rational-coin classification. -/
theorem ordinary_coin [Algebra K ℂ] (h : AlgebraicIndependent K primeLogs)
    (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hc : Nat.Coprime u v)
    (ordinary : ¬Exceptional u v) :
    AlgebraicIndependent K (pair ((u:ℝ)/(u+v))) := by
  have hv := hu.trans_le huv
  have hN : 0 < u+v := by omega
  have huN : Nat.Coprime u (u+v) := by simpa using hc
  have hvN : Nat.Coprime v (u+v) := by simpa using hc.symm
  rcases choose_factors u v hu huv hc ordinary with
    ⟨⟨p,hp,dp,np⟩,⟨q,hq,dq,nq⟩⟩|⟨⟨p,hp,dp,np⟩,⟨q,hq,dq,nq⟩⟩|⟨⟨p,hp,dp,np⟩,⟨q,hq,dq,nq⟩⟩
  · apply coin_of_minor h u v p q hu hv np nq
    simp [minor,valuation,zero_exponent hp dp huN.symm,zero_exponent hp dp hvN.symm,
      zero_exponent hq dq hc.symm,zero_exponent hq dq hvN,
      nz_exponent (K:=K) hp dp hN,nz_exponent (K:=K) hq dq hv]
  · apply coin_of_minor h u v p q hu hv np nq
    simp [minor,valuation,zero_exponent hp dp huN.symm,zero_exponent hp dp hvN.symm,
      zero_exponent hq dq hc,zero_exponent hq dq huN,
      nz_exponent (K:=K) hp dp hN,nz_exponent (K:=K) hq dq hu]
  · apply coin_of_minor h u v p q hu hv np nq
    simp [minor,valuation,zero_exponent hp dp huN,zero_exponent hp dp hc,
      zero_exponent hq dq hc.symm,zero_exponent hq dq hvN,
      nz_exponent (K:=K) hp dp hu,nz_exponent (K:=K) hq dq hv]

/-- The two exceptional families have explicit relations. -/
theorem power_relations (v m : ℕ) (hv : 0 < v) :
    let x := 1/(1+(v:ℝ))
    (v = 2^m → variance x = (v:ℝ)*m^2/(1+v)^2) ∧
    (1+v = 2^m → v*variance x = (m-mean x)^2) := by
  have two : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have ids := coin_id 1 v (by decide) hv
  simp only [Nat.cast_one,Real.log_one,sub_zero,one_mul] at ids
  dsimp only
  constructor
  · intro hm
    have e : (v:ℝ) = 2^m := by exact_mod_cast hm
    rw [ids.2,show Real.log v = m * Real.log 2 from by rw [e,Real.log_pow]]
    field_simp
  · intro hm
    have e : 1+(v:ℝ) = 2^m := by exact_mod_cast hm
    rw [ids.2,ids.1,show Real.log (1+(v:ℝ)) = m * Real.log 2 from by rw [e,Real.log_pow]]
    field_simp
    ring

private lemma not_pair [Algebra K ℂ] (x : Bool → ℂ) (P : MvPolynomial Bool K)
    (Q : K) (he : x true = aeval x P) (h0 : ∀ t : K, eval (fun i : Bool => if i then t else 0) P = Q)
    (hi : AlgebraicIndependent K x) : False := by
  have eq : X true - P = (0:MvPolynomial Bool K) :=
    hi.eq_zero_of_aeval_eq_zero _ (by rw [map_sub,aeval_X,he,sub_self])
  have e := congrArg (eval (fun i : Bool => if i then Q+1 else 0)) eq
  simp only [map_sub,eval_X,h0,map_zero] at e
  simp at e

/-- Full dichotomy for reduced rational binary laws with numerator at most
half the denominator. This includes necessity as well as sufficiency. -/
theorem coin_classification [Algebra K ℂ] (h : AlgebraicIndependent K primeLogs)
    (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hc : Nat.Coprime u v) :
    AlgebraicIndependent K (pair ((u:ℝ)/(u+v))) ↔ ¬Exceptional u v := by
  refine ⟨?_, ordinary_coin h u v hu huv hc⟩
  intro hi bad
  obtain ⟨rfl,bad⟩ := bad
  rw [Nat.cast_one] at hi
  rcases bad with ⟨m,hm⟩ | ⟨m,hm⟩
  · let c : K := (v:K)*m^2/(1+v)^2
    have eq := (power_relations v m huv).1 hm
    simp only [one_div] at eq
    exact not_pair _ (C c) c (by simp [pair,c,eq])
      (by intro t; simp) hi
  · let P : MvPolynomial Bool K := C (v:K)⁻¹ * (C (m:K) - X false)^2
    have vv : (v:ℂ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
    refine not_pair _ P ((v:K)⁻¹*m^2) ?_ ?_ hi
    · have eq := congrArg Complex.ofReal ((power_relations v m huv).2 hm)
      simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
        Complex.ofReal_sub] at eq
      simp only [P,map_mul,aeval_C,map_inv₀,map_natCast,map_pow,map_sub,aeval_X]
      simp only [pair,if_true,Bool.false_eq_true,if_false]
      rw [← eq,inv_mul_cancel_left₀ vv]
    · intro t
      simp [P]

/-- Numerator of the reciprocal-integer Z-channel capacity argument.
Here a = 1/(k+1), b = k/(k+1). -/
def zNum (k : ℕ) := (k+1)^(k+1) + k^k

private lemma zLarge (k : ℕ) (hk : 2 ≤ k) : 1 < zNum k := by
  have a := Nat.le_self_pow (show k ≠ 0 by omega) k
  unfold zNum
  omega

private lemma zFactors (k : ℕ) (hk : 2 ≤ k) :
    OddFactor (zNum k) ∧ (zNum k).Coprime k ∧ (zNum k).Coprime (k+1) := by
  have pair : Nat.Coprime k (k+1) := by simp
  have a : (zNum k).Coprime (k^k) := Nat.coprime_add_self_left.mpr
    (pair.symm.pow _ _)
  have b : (zNum k).Coprime ((k+1)^(k+1)) := Nat.coprime_self_add_left.mpr
    (pair.pow _ _)
  have e : (zNum k).Coprime k := a.of_dvd_right (dvd_pow_self k (by omega))
  have f : (zNum k).Coprime (k+1) := b.of_dvd_right (dvd_pow_self _ (by omega))
  refine ⟨odd_factor _ (zLarge k hk) ?_, e, f⟩
  intro hc
  by_cases even : 2 ∣ k
  · have u := Nat.dvd_gcd hc even
    rw [e.gcd_eq_one] at u
    omega
  have u := Nat.dvd_gcd hc (show 2 ∣ k+1 by omega)
  rw [f.gcd_eq_one] at u
  omega

private lemma zRank [Algebra K ℂ] (h : AlgebraicIndependent K primeLogs)
    (k : ℕ) (hk : 2 ≤ k) :
    AlgebraicIndependent K (twoRatios (zNum k) ((k+1)^(k+1)) k (k+1)) := by
  obtain ⟨⟨p,hp,dp,np⟩,e,f⟩ := zFactors k hk
  have hz : 0 < zNum k := by linarith [zLarge k hk]
  have pair : Nat.Coprime k (k+1) := by simp
  by_cases even : 2 ∣ k
  · obtain ⟨q,hq,dq,nq⟩ := odd_factor (k+1) (by omega) (by omega)
    apply rank_two h _ _ _ _ p q np nq
    simp [minor,valuation,zero_exponent hp dp e,zero_exponent hp dp f,
      zero_exponent hq dq pair.symm,
      nz_exponent (K:=K) hp dp hz,nz_exponent (K:=K) hq dq (by omega)]
  · obtain ⟨q,hq,dq,nq⟩ := odd_factor k hk even
    apply rank_two h _ _ _ _ p q np nq
    simp [minor,valuation,zero_exponent hp dp e,zero_exponent hp dp f,
      zero_exponent hq dq pair,
      nz_exponent (K:=K) hp dp hz,nz_exponent (K:=K) hq dq (by omega)]

/-- Input probability, expressed as an integer ratio. -/
def zWeight (k : ℕ) : ℝ := ((k+1)*k^k:ℕ) / (zNum k : ℝ)

/-- The three occupied cells of a channel with rows (1,0) and (b,a).
The second input has probability w. Both moments use base two. -/
def zMean (a w : ℝ) : ℝ :=
  (1-w)*info (1-a*w) + w*(1-a)*(info (1-a*w) - info (1-a)) + w*a*info w

def zVariance (a w : ℝ) : ℝ :=
  (1-w)*(info (1-a*w) - zMean a w)^2 +
    w*(1-a)*(info (1-a*w) - info (1-a) - zMean a w)^2 +
    w*a*(info w - zMean a w)^2

def zPair (k : ℕ) (i : Bool) : ℂ :=
  let a := 1/((k:ℝ)+1)
  if i then (zVariance a (zWeight k) : ℂ) else (zMean a (zWeight k) : ℂ)

/-- The equal-divergence input for the reciprocal-integer channels is
interior. This also fixes the stochastic interpretation of the formulas. -/
theorem zWeight_valid (k : ℕ) (hk : 2 ≤ k) :
    0 < zWeight k ∧ zWeight k < 1 := by
  have hz : 0 < (zNum k:ℝ) := by exact_mod_cast (show 0 < zNum k by linarith [zLarge k hk])
  unfold zWeight
  have kpos : 0 < k := by omega
  constructor
  · positivity
  apply (div_lt_one hz).mpr
  have lt : k^(k+1) < (k+1)^(k+1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  rw [pow_succ k] at lt
  exact_mod_cast (show (k+1)*k^k < zNum k from by unfold zNum; nlinarith only [lt])

private lemma z_three (k : ℕ) (hk : 2 ≤ k) :
    let a := 1/((k:ℝ)+1)
    let A := (Real.log (zNum k) - Real.log (((k+1)^(k+1):ℕ):ℝ))/Real.log 2
    let B := (Real.log k - Real.log ((k+1:ℕ):ℝ))/Real.log 2
    info (1-a*zWeight k) = A ∧ info (1-a) = -B ∧ info (zWeight k) = A - k*B := by
  have sk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hz : 0 < (zNum k:ℝ) := by exact_mod_cast (show 0 < zNum k by linarith [zLarge k hk])
  have z : ((zNum k):ℝ) = ((k:ℝ)+1)^(k+1) + (k:ℝ)^k := by
    unfold zNum
    push_cast
    rfl
  have p : 0 < (k:ℝ)+1 := by positivity
  have f : 1 - 1/((k:ℝ)+1) * zWeight k = ((k:ℝ)+1)^(k+1)/(zNum k:ℝ) := by
    unfold zWeight
    push_cast
    field_simp
    linarith only [z]
  have g : 1 - 1/((k:ℝ)+1) = k/((k:ℝ)+1) := by field_simp; ring
  dsimp only
  unfold info
  rw [f,g,Real.log_div (by positivity) hz.ne',Real.log_div sk.ne' p.ne']
  unfold zWeight
  push_cast
  rw [Real.log_div (by positivity) hz.ne',Real.log_mul p.ne' (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast
  constructor
  · ring
  constructor <;> ring

/-- Formulas for the mean and variance of the three information values. -/
theorem zFormula (k : ℕ) (hk : 2 ≤ k) :
    let a := 1/((k:ℝ)+1)
    let A := (Real.log (zNum k) - Real.log (((k+1)^(k+1):ℕ):ℝ))/Real.log 2
    let B := (Real.log k - Real.log ((k+1:ℕ):ℝ))/Real.log 2
    zMean a (zWeight k) = A ∧ zVariance a (zWeight k) = zWeight k*k*B^2 := by
  obtain ⟨f,g,h⟩ := z_three k hk
  dsimp only
  have mean_eq : zMean (1/((k:ℝ)+1)) (zWeight k) = info (1-1/((k:ℝ)+1)*zWeight k) := by
    unfold zMean
    rw [f,g,h]
    field_simp
    ring
  refine ⟨mean_eq.trans f,?_⟩
  unfold zVariance
  rw [mean_eq,f,g,h]
  field_simp
  ring

/-- The reciprocal-integer Z-channel application of prime logarithms. -/
theorem reciprocal_z [Algebra K ℂ] (h : AlgebraicIndependent K primeLogs)
    (k : ℕ) (hk : 2 ≤ k) : AlgebraicIndependent K (zPair k) := by
  have hi := zRank h k hk
  let c : K := (((k+1)*k^k:ℕ):K)/(zNum k:K)*k
  have hc : c ≠ 0 := by
    have hz : 0 < zNum k := by linarith [zLarge k hk]
    have kp : 0 < k := by omega
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast (show (k+1)*k^k ≠ 0 by positivity))
      (by exact_mod_cast hz.ne')) (by exact_mod_cast kp.ne')
  have tr := affine_power _ hi (0:K) 0 c hc 2 (by decide)
  convert! tr using 1
  funext i
  unfold zPair
  dsimp only
  rw [(zFormula k hk).1,(zFormula k hk).2]
  cases i <;> simp [twoRatios,c,zWeight]

end
end Extensions.Entropy
