import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite inequalities for secret-key agreement with trusted helpers.
This file concerns nonnegative weights. It states its pointwise
hypotheses and the normalization needed at each reduction explicitly. -/
namespace Extensions.Advantage
open Finset Real
noncomputable section

variable {I J D K : Type*}

/-- The factor is s, not s², in the squared probability inequality.
P is a diagonal outcome probability for a unit vector effect,
λ are Schmidt weights and w are absolute responses. -/
theorem schmidt [Fintype I] (w a b lam : I → ℝ) (P A B s : ℝ)
    (wn : ∀ i, 0 ≤ w i) (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (ln : ∀ i, 0 ≤ lam i) (pn : 0 ≤ P) (An : 0 ≤ A) (Bn : 0 ≤ B)
    (width : (Fintype.card I:ℝ) ≤ s)
    (response : P ≤ (∑ i, √(lam i)*w i)^2)
    (operator : (∑ i, w i ^ 2) ≤ A)
    (product : ∀ i, w i ^ 2 ≤ B*a i*b i) :
    P^2 ≤ s*A*B*(∑ i, lam i*a i)*(∑ i, lam i*b i) := by
  have one : P ≤ (∑ i, w i)*(∑ i, lam i*w i) := by
    refine response.trans (sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => wn i) (fun i _ => mul_nonneg (ln i) (wn i)) ?_)
    intro i _
    rw [mul_pow,sq_sqrt (ln i)]
    exact le_of_eq (by ring)
  have f : (∑ i, w i)^2 ≤ s*A := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ)) w
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul width operator
      (sum_nonneg fun i _ => sq_nonneg _) ((Nat.cast_nonneg _).trans width))
  have g : (∑ i, lam i*w i)^2 ≤ (∑ i, lam i*a i)*(∑ i, B*(lam i*b i)) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (ln i) (an i))
      (fun i _ => mul_nonneg Bn (mul_nonneg (ln i) (bn i))) ?_
    intro i _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (product i) (sq_nonneg (lam i))).trans_eq (by ring)
  rw [← mul_sum] at g
  have t := pow_le_pow_left₀ pn one 2
  rw [mul_pow] at t
  exact t.trans ((mul_le_mul f g (sq_nonneg _)
      (mul_nonneg ((Nat.cast_nonneg _).trans width) An)).trans_eq (by ring))

/-- Extension to sums of positive rank-one effects. -/
theorem mixture [Fintype I] (p a b : I → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (test : ∀ i, p i^2 ≤ C*a i*b i) :
    (∑ i, p i)^2 ≤ C * (∑ i, a i) * (∑ i, b i) := by
  rw [Finset.mul_sum (s:=univ) (f:=a) C]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg hc (ha i)) (fun i _ => hb i) (fun i _ => test i)

/-- The local conservation condition when two group runs generate
a public message. The other group factors are unchanged. -/
theorem message [Fintype I] (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sum_p : ∑ i, p i ≤ 1) (sum_q : ∑ i, q i ≤ 1) :
    ∑ i, √(p i*q i) ≤ 1 := by
  have aux : (∑ i, √(p i*q i))^2 ≤ (∑ i, p i)*(∑ i, q i) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hp i) (fun i _ => hq i)
      (fun i _ => (sq_sqrt (mul_nonneg (hp i) (hq i))).le)
  have u := aux.trans (mul_le_mul sum_p sum_q (sum_nonneg fun i _ => hq i) zero_le_one)
  nlinarith


private lemma am_large [Fintype J] (a : J → ℝ) (nn : ∀ j, 0 ≤ a j)
    (h : 1 < ∏ j, a j) : (Fintype.card J:ℝ) < ∑ j, a j := by
  have pos (j : J) : 0 < a j := by
    refine lt_of_le_of_ne (nn j) ?_
    intro z
    have e := prod_eq_zero (s:=univ) (f:=a) (mem_univ j) z.symm
    linarith
  have l := Real.log_pos h
  rw [Real.log_prod (fun i _ => (pos i).ne')] at l
  have t := sum_le_sum (s:=univ) (fun j _ => Real.log_le_sub_one_of_pos (pos j))
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at t
  linarith

/-- Finite Hölder comparison, with no division by a possibly zero mass. -/
theorem sum_power [Fintype I] [Fintype J] [Nonempty J] (w : I → ℝ) (f : J → I → ℝ)
    (A B : ℝ) (hn : ∀ i, 0 ≤ w i) (hf : ∀ j i, 0 ≤ f j i)
    (ha : 0 < A) (hb : 0 ≤ B)
    (bound : ∀ i, A*w i^Fintype.card J ≤ B * ∏ j, f j i) :
    A*(∑ i, w i)^Fintype.card J ≤ B * ∏ j, ∑ i, f j i := by
  classical
  by_contra! h
  let W := ∑ i, w i
  let F (j : J) := ∑ i, f j i
  let n := Fintype.card J
  have m : 0 < n := Fintype.card_pos
  have fn (j : J) : 0 ≤ F j := sum_nonneg fun i _ => hf j i
  have wp : 0 < W := by
    refine lt_of_le_of_ne (sum_nonneg (fun i _ => hn i)) ?_
    intro z
    change B * (∏ j, F j) < A*W^n at h
    rw [← z,zero_pow m.ne',mul_zero] at h
    exact h.not_ge (mul_nonneg hb (prod_nonneg fun j _ => fn j))
  obtain ⟨i0,p0⟩ : ∃ i, 0 < w i := by
    by_contra! no
    have u : W ≤ 0 := sum_nonpos fun i _ => no i
    exact wp.not_ge u
  have fp (j : J) : 0 < F j := by
    have pos : 0 < B * ∏ j, f j i0 := (mul_pos ha (pow_pos p0 _)).trans_le (bound i0)
    have nz : 0 < f j i0 := by
      refine lt_of_le_of_ne (hf _ _) ?_
      intro z
      rw [prod_eq_zero (mem_univ j) z.symm,mul_zero] at pos
      exact lt_irrefl _ pos
    exact nz.trans_le (single_le_sum (f:=f j) (fun i _ => hf j i) (mem_univ i0))
  let x (i : I) := W * ∑ j, f j i/F j
  have strict (i : I) (hi : 0 < w i) : (n:ℝ)*w i < x i := by
    have cmp : (w i)^n * ∏ j, F j < W^n * ∏ j, f j i := by
      have hh := mul_lt_mul_of_pos_left h (pow_pos hi n)
      have gg := mul_le_mul_of_nonneg_left (bound i) (pow_pos wp n).le
      change B*(∏ j, F j) < A*W^n at h
      have bp : 0 < B :=
        pos_of_mul_pos_left ((mul_pos ha (pow_pos hi _)).trans_le (bound i))
          (prod_nonneg (fun j _ => hf j i))
      apply lt_of_mul_lt_mul_left _ bp.le
      change (w i)^n*(B*(∏ j, F j)) < (w i)^n*(A*W^n) at hh
      change W^n * (A * w i ^ n) ≤ W^n * (B * ∏ j, f j i) at gg
      linarith only [hh,gg]
    have z := am_large (fun j => W/w i * (f j i/F j))
      (fun j => mul_nonneg (div_nonneg wp.le hi.le) (div_nonneg (hf j i) (fp j).le))
      (by
        rw [prod_mul_distrib,prod_const,card_univ,div_pow,prod_div_distrib,div_mul_div_comm]
        exact (one_lt_div (mul_pos (pow_pos hi _) (prod_pos fun j _ => fp j))).mpr cmp)
    rw [← mul_sum,div_mul_eq_mul_div] at z
    exact (lt_div_iff₀ hi).mp z
  have weak (i : I) : (n:ℝ)*w i ≤ x i := by
    rcases (hn i).eq_or_lt with z|p
    · rw [← z,mul_zero]
      exact mul_nonneg wp.le (sum_nonneg fun j _ => div_nonneg (hf j i) (fp j).le)
    exact (strict i p).le
  have total : ∑ i, x i = W*n := by
    unfold x
    rw [← mul_sum,sum_comm]
    have u (j : J) : ∑ i, f j i/F j = 1 := by
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ (fp j).ne'
    simp [u,n]
  have lt := sum_lt_sum (s:=univ) (fun i _ => weak i) ⟨i0,mem_univ _,strict i0 p0⟩
  rw [total,← mul_sum] at lt
  exact lt.ne (mul_comm _ _)


/-- Overlap with a perfect secret key. Here r is the public transcript
law, p gives actual diagonal joint probabilities, Q gives six forced
local runs, N may be any positive ideal alphabet size. C includes the
inventory and bound on Schmidt number. The conclusion has no logs
or approximation. -/
theorem six_sets [Fintype K] [Fintype D]
    (p : D → K → ℝ) (Q : Fin 6 → D → K → ℝ) (r : D → ℝ) (C N : ℝ)
    (pn : ∀ d k, 0 ≤ p d k) (qn : ∀ i d k, 0 ≤ Q i d k) (rn : ∀ d, 0 ≤ r d)
    (cn : 0 ≤ C) (nn : 0 < N)
    (pointwise : ∀ d k, (p d k)^2 ≤ C * ∏ i, Q i d k)
    (mass : ∑ d, r d ≤ 1) (causal : ∑ d, √(∏ i, ∑ k, Q i d k) ≤ 1) :
    N^4 * (∑ d, ∑ k, min (p d k) (r d/N))^6 ≤ C := by
  let m (d : D) (k : K) := min (p d k) (r d/N)
  have mn (d : D) (k : K) : 0 ≤ m d k := le_min (pn d k) (div_nonneg (rn d) nn.le)
  let g (d : D) := √(∏ i, ∑ k, Q i d k)
  have gn (d : D) : 0 ≤ g d := sqrt_nonneg _
  let factors (j : Fin 6) (d : D) := if j.val < 2 then g d else r d
  have hn (j : Fin 6) (d : D) : 0 ≤ factors j d := by
    unfold factors
    split
    · exact gn d
    exact rn d
  have cols (j : Fin 6) : ∑ d, factors j d ≤ 1 := by
    unfold factors
    split
    · exact causal
    exact mass
  have six (d : D) : ∏ j, factors j d = (r d)^4 * ∏ i, ∑ k, Q i d k := by
    have gg : g d ^ 2 = ∏ i, ∑ k, Q i d k :=
      sq_sqrt (prod_nonneg fun i _ => sum_nonneg fun k _ => qn i d k)
    rw [← gg]
    norm_num [Fin.prod_univ_succ,factors]
    ring
  have inner (d : D) : N^4 * (∑ k, m d k)^Fintype.card (Fin 6) ≤ C * ∏ j, factors j d := by
    rw [six,← mul_assoc]
    refine sum_power (m d) (fun j k => Q j d k) (N^4) (C*(r d)^4)
      (mn d) (fun j => qn j d) (by positivity)
      (mul_nonneg cn (by positivity)) ?_
    intro k
    have z := (le_div_iff₀ nn).mp (min_le_right (p d k) (r d/N))
    change m d k * N ≤ r d at z
    have power := pow_le_pow_left₀ (mul_nonneg (mn d k) nn.le) z 4
    have point := (pow_le_pow_left₀ (mn d k) (min_le_left (p d k) (r d/N)) 2).trans
      (pointwise d k)
    have h := mul_le_mul power point (sq_nonneg _) (by positivity)
    rw [Fintype.card_fin]
    calc
      _ = (m d k*N)^4 * (m d k)^2 := by ring
      _ ≤ (r d)^4 * (C * ∏ j, Q j d k) := h
      _ = _ := by ring
  have big := sum_power (fun d => ∑ k, m d k) factors (N^4) C
    (fun d => sum_nonneg fun k _ => mn d k) hn (by positivity) cn inner
  rw [Fintype.card_fin] at big
  have u : ∏ j, ∑ d, factors j d ≤ 1 :=
    prod_le_one (fun j _ => sum_nonneg fun d _ => hn j d) (fun j _ => cols j)
  exact big.trans ((mul_le_mul_of_nonneg_left u cn).trans_eq (mul_one C))


/-- For an ordinary partition into m+1 terminal-bearing groups.
Here the input is the pointwise product bound, rather than its square. -/
theorem partition [Fintype D] [Fintype K] (m : ℕ)
    (p : D → K → ℝ) (Q : Fin (m+1) → D → K → ℝ) (r : D → ℝ) (C N : ℝ)
    (pn : ∀ d k, 0 ≤ p d k) (qn : ∀ i d k, 0 ≤ Q i d k) (rn : ∀ d, 0 ≤ r d)
    (cn : 0 ≤ C) (nn : 0 < N)
    (pointwise : ∀ d k, p d k ≤ C * ∏ i, Q i d k)
    (mass : ∑ d, r d ≤ 1) (causal : ∑ d, (∏ i, ∑ k, Q i d k) ≤ 1) :
    N^m * (∑ d, ∑ k, min (p d k) (r d/N))^(m+1) ≤ C := by
  let v (d : D) (k : K) := min (p d k) (r d/N)
  have vn (d : D) (k : K) : 0 ≤ v d k := le_min (pn d k) (div_nonneg (rn d) nn.le)
  let g (d : D) := ∏ i, ∑ k, Q i d k
  have gn (d : D) : 0 ≤ g d := prod_nonneg fun i _ => sum_nonneg fun k _ => qn i d k
  let factors (j : Fin (m+1)) (d : D) := if j=0 then g d else r d
  have hn (j : Fin (m+1)) (d : D) : 0 ≤ factors j d := by
    unfold factors
    split
    · exact gn d
    exact rn d
  have cols (j : Fin (m+1)) : ∑ d, factors j d ≤ 1 := by
    unfold factors
    split
    · exact causal
    exact mass
  have inner (d : D) : N^m * (∑ k, v d k)^Fintype.card (Fin (m+1)) ≤ C * ∏ j, factors j d := by
    have hc : ∏ j, factors j d = (r d)^m * ∏ i, ∑ k, Q i d k := by
      simp [Fin.prod_univ_succ,factors,g,mul_comm]
    rw [hc,← mul_assoc]
    refine sum_power (v d) (fun j k => Q j d k) (N^m) (C*(r d)^m)
      (vn d) (fun j => qn j d) (by positivity)
      (mul_nonneg cn (pow_nonneg (rn d) _)) ?_
    intro k
    have z : v d k * N ≤ r d := (le_div_iff₀ nn).mp (min_le_right (p d k) (r d/N))
    have power := pow_le_pow_left₀ (mul_nonneg (vn d k) nn.le) z m
    have point : v d k ≤ C * ∏ i, Q i d k := (min_le_left _ _).trans (pointwise d k)
    rw [Fintype.card_fin]
    calc
      _ = (v d k*N)^m * v d k := by rw [pow_succ,mul_pow]; ring
      _ ≤ (r d)^m * (C * ∏ j, Q j d k) := mul_le_mul power point (vn d k) (pow_nonneg (rn d) _)
      _ = _ := by ring
  have big := sum_power (fun d => ∑ k, v d k) factors (N^m) C
    (fun d => sum_nonneg fun k _ => vn d k) hn (by positivity) cn inner
  rw [Fintype.card_fin] at big
  have u : ∏ j, ∑ d, factors j d ≤ 1 :=
    prod_le_one (fun j _ => sum_nonneg fun d _ => hn j d) (fun j _ => cols j)
  exact big.trans ((mul_le_mul_of_nonneg_left u cn).trans_eq (mul_one C))


/-- A tree of public messages. The path weight is multiplied by
the geometric mean of the speaker's two conditional message laws.
The ordinary partition case takes the two laws equal. -/
inductive Causal {D : Type*} [DecidableEq D] (z : D → ℝ) : Finset D → ℝ → Prop where
  | leaf (d : D) (a : ℝ) (h : z d = a) : Causal z {d} a
  | branch (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (p q : Fin n → ℝ)
      (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
      (sp : ∑ i, p i ≤ 1) (sq : ∑ i, q i ≤ 1)
      (sub : Fin n → Finset D)
      (dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint sub)
      (next : ∀ i, Causal z (sub i) (a * √(p i * q i))) :
      Causal z (univ.biUnion sub) a

theorem causal_sum [DecidableEq D] (z : D → ℝ) (s : Finset D) (a : ℝ)
    (tree : Causal z s a) : ∑ d ∈ s, z d ≤ a := by
  induction tree with
  | leaf d a h => rw [sum_singleton,h]
  | branch a ha n p q hp hq sp sq sub dis _ ih =>
    rw [sum_biUnion dis]
    have t := sum_le_sum (s:=univ) (fun i _ => ih i)
    rw [← mul_sum] at t
    exact t.trans ((mul_le_mul_of_nonneg_left (message p q hp hq sp sq) ha).trans_eq (mul_one a))

/-- The probability of a set of transcripts where the rank falls
below the chosen threshold, from a TV bound in overlap form. -/
theorem low_rank_mass [Fintype K] [Fintype D]
    (p : D → K → ℝ) (r : D → ℝ) (N ε M : ℝ) (S : Finset D)
    (normal : ∑ d, r d = 1)
    (close : 1-ε ≤ ∑ d, ∑ k, min (p d k) (r d/N))
    (dominates : ∀ d, (∑ k, p d k) ≤ r d)
    (bound : (∑ d ∈ S, ∑ k, min (p d k) (r d/N)) ≤ M) :
    ∑ d ∈ S, r d ≤ M+ε := by
  classical
  have cmp (d) : (∑ k, min (p d k) (r d/N)) ≤ r d :=
    (sum_le_sum (fun k _ => min_le_left (p d k) (r d/N))).trans (dominates d)
  have aux := sum_le_sum (s:=univ \ S) (fun d _ => cmp d)
  have a := sum_sdiff (subset_univ S) (f:=r)
  have b := sum_sdiff (subset_univ S) (f:=fun d => ∑ k, min (p d k) (r d/N))
  linarith only [a,b,aux,normal,close,bound]


/-- Start with a complex linear branch amplitude on the selected
Schmidt product vectors. A uniform estimate on arbitrary superpositions
and bounds on the individual vectors give the sharp factor card I. -/
theorem coherent_response [Fintype I] (u c : I → ℂ) (a b : I → ℝ) (A B : ℝ)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (An : 0 ≤ A) (Bn : 0 ≤ B)
    (uniform : ∀ v : I → ℂ, ‖∑ i, v i*u i‖^2 ≤ A * ∑ i, ‖v i‖^2)
    (product : ∀ i, ‖u i‖^2 ≤ B*a i*b i) :
    ‖∑ i, c i*u i‖^4 ≤ (Fintype.card I:ℝ)*A*B*
          (∑ i, ‖c i‖^2*a i)*(∑ i, ‖c i‖^2*b i) := by
  have bound : ∑ i, ‖u i‖^2 ≤ A := by
    have est := uniform (fun i => (star (u i)))
    have eval (i : I) : (star (u i)) * u i = ((‖u i‖^2:ℝ):ℂ) := by
      rw [mul_comm,← Complex.normSq_eq_norm_sq]
      exact Complex.mul_conj (u i)
    have nn : 0 ≤ ∑ i, ‖u i‖^2 := sum_nonneg fun i _ => sq_nonneg _
    simp only [eval,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg nn,norm_star] at est
    by_contra! h
    exact est.not_gt (by nlinarith only [h,An,mul_pos (An.trans_lt h) (sub_pos.mpr h)])
  have h : ‖∑ i, c i*u i‖^2 ≤ (∑ i, √(‖c i‖^2)*‖u i‖)^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [Real.sqrt_sq (norm_nonneg _),norm_mul] using
      (norm_sum_le (univ : Finset I) (fun i => c i*u i))
  have aux := schmidt (fun i => ‖u i‖) a b (fun i => ‖c i‖^2) _ A B _
    (fun _ => norm_nonneg _) an bn (fun _ => sq_nonneg _)
    (sq_nonneg _) An Bn le_rfl h bound product
  rwa [← pow_mul] at aux

end
end Extensions.Advantage
