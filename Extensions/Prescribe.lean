import Extensions.Laws
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A rational channel realizing several prescribed information variances at
the same capacity. The formulas use nats, so division by (log 2)^2 converts
the reported variances to bits squared. -/
namespace Extensions.Prescribe
open Finset Real Laws
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

def mass (c : I → ℚ) (m : ℕ) : Option (I × Bool) → ℚ
  | none => 1 - (∑ i, c i) / m
  | some (i,true) => c i / ((m:ℚ)*(m+1))
  | some (i,false) => c i / ((m:ℚ)+1)

def ratio (B : ℚ) (r : I → ℚ) (m : ℕ) : Option (I × Bool) → ℚ
  | none => B
  | some (i,true) => B*(r i)^m
  | some (i,false) => B/r i

def target (c r : I → ℚ) := ∑ i, (c i:ℝ)*(log (r i : ℝ))^2

def variance (L : Law I) (C : ℝ) :=
  ∑ i, (L.p i:ℝ) * (log (L.r i:ℝ) - C)^2

private lemma sum_div {K : Type*} [Field K] (f : I → K) (m : K) :
    (∑ i, f i) / m = ∑ i, f i / m := by simp [div_eq_mul_inv,sum_mul]

private lemma total_mass (c : I → ℚ) {m : ℕ} (hm : 0 < m) :
    ∑ i, mass c m i = 1 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mass,sum_add_distrib,← sum_div]
  have pos : 0 < (m:ℚ) := by exact_mod_cast hm
  field_simp
  ring

private lemma cell (B r c : ℚ) (m : ℕ) (hb : 0 < B) (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hm : 0 < m) :
    B * ((c / ((m:ℚ)*(m+1)))/(B*r^m) + (c / ((m:ℚ)+1))/(B/r)) ≤
      c/m + c*(r-1)/((m:ℚ)+1) := by
  have pos : 0 < (m:ℚ) := by exact_mod_cast hm
  have rp : 0 < r := by linarith
  have le := div_le_self (show 0 ≤ c / ((m:ℚ)*(m+1)) by positivity) (one_le_pow₀ hr (n:=m))
  calc
    _ = (c / ((m:ℚ)*(m+1)))/r^m + c*r/((m:ℚ)+1) := by field_simp
    _ ≤ c / ((m:ℚ)*(m+1)) + c*r/((m:ℚ)+1) := add_le_add_left le _
    _ = _ := by field_simp; ring

private lemma fits (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i) (hm : 0 < m)
    (budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1)) :
    ∑ i, mass c m i / ratio B r m i ≤ 1 := by
  have pos : 0 < (m:ℚ) := by exact_mod_cast hm
  have bp : 0 < B := by linarith
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  apply (mul_le_mul_iff_right₀ bp).mp
  rw [mul_add,mul_sum]
  simp only [Fintype.sum_bool,mass,ratio,mul_div_cancel₀ _ bp.ne',mul_one]
  have b := sum_le_sum (s := (univ : Finset I))
    (fun i _ => cell B (r i) (c i) m bp (hr i) (hc i) hm)
  rw [sum_add_distrib,← sum_div,← sum_div] at b
  have h : (∑ i, c i*(r i-1))/((m:ℚ)+1) ≤ B-1 :=
    (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (B-1)])
  linarith only [b,h]

/-- At each index the two rare atoms cancel in the first log moment
and supply exactly one prescribed summand in the second. -/
def law (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i) (hm : 0 < m)
    (room : (∑ i, c i) ≤ m)
    (budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1)) :
    Law (Option (I × Bool)) where
  p := mass c m
  r := ratio B r m
  nonneg := by
    have pos : 0 < (m:ℚ) := by exact_mod_cast hm
    rintro (_|⟨i,_|_⟩)
    · exact sub_nonneg.mpr ((div_le_one pos).mpr room)
    · exact div_nonneg (hc i) (by positivity)
    exact div_nonneg (hc i) (by positivity)
  unit := total_mass c hm
  pos := by
    have b : 0 < B := by linarith
    have k (i : I) : 0 < r i := zero_lt_one.trans_le (hr i)
    rintro (_|⟨i,_|_⟩)
    · exact b
    · exact div_pos b (k i)
    exact mul_pos b (pow_pos (k i) _)
  fit := fits B c r m hb hc hr hm budget

private lemma raw (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hr : ∀ i, 1 ≤ r i) (hm : 0 < m) (i : I) :
    let P := fun t => (mass c m (some (i,t)):ℝ)
    let L := fun t => log (ratio B r m (some (i,t)) : ℝ)
    (∑ t, P t * L t) = (c i:ℝ) * log B / m ∧
    (∑ t, P t * (L t - log B)^2) = (c i:ℝ)*(log (r i:ℝ))^2 := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by linarith)
  have rp : (0:ℝ) < r i := by exact_mod_cast (zero_lt_one.trans_le (hr i))
  dsimp only
  simp only [Fintype.sum_bool,mass,ratio]
  push_cast
  rw [Real.log_mul bp.ne' (pow_ne_zero _ rp.ne'),Real.log_pow,Real.log_div bp.ne' rp.ne']
  constructor <;> field_simp <;> ring

/-- The prescribed law has the required two log moments. -/
theorem law_moments (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i) (hm : 0 < m)
    (room : (∑ i, c i) ≤ m)
    (budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1)) :
    let L := law B c r m hb hc hr hm room budget
    L.mean = log B ∧ variance L (log B) = target c r := by
  intro L
  have a := raw B c r m hb hr hm
  dsimp only at a
  constructor
  · unfold Law.mean
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [L,law,fun i => (a i).1]
    simp only [mass,ratio]
    push_cast
    rw [← sum_div,← sum_mul]
    ring
  unfold variance
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [L,law,fun i => (a i).2]
  simp only [ratio,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add,target]

/-- A common parameter for every prescribed sum in a finite list. -/
theorem prescribe (B : ℚ) (hb : 1 < B) (c r : A → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i) :
    ∃ L : A → Law (Option (I × Bool)), ∀ a,
      (L a).mean = log B ∧ variance (L a) (log B) = target (c a) (r a) := by
  let cost := fun a => (∑ i, c a i) + (∑ i, c a i*(r a i-1))/(B-1)
  have dn := sub_pos.mpr hb
  have pn (a : A) : 0 ≤ ∑ i, c a i := sum_nonneg fun i _ => hc a i
  have rn (a : A) : 0 ≤ (∑ i, c a i*(r a i-1))/(B-1) :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (hc a i) (sub_nonneg.mpr (hr a i))) dn.le
  have nn (a : A) : 0 ≤ cost a := add_nonneg (pn a) (rn a)
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ a, cost a)
  have pos : 0 < m := by
    exact_mod_cast lt_of_le_of_lt (sum_nonneg fun a _ => nn a) hm
  have bound (a : A) : cost a < m :=
    lt_of_le_of_lt (single_le_sum (f:=cost) (fun i _ => nn i) (mem_univ a)) hm
  have room (a : A) : (∑ i, c a i) ≤ m :=
    le_trans (le_add_of_nonneg_right (rn a)) (bound a).le
  have fit (a : A) : (∑ i, c a i*(r a i-1)) ≤ ((m:ℚ)+1)*(B-1) := by
    apply (div_le_iff₀ dn).mp
    exact (le_add_of_nonneg_left (pn a)).trans ((bound a).le.trans (by linarith))
  exact ⟨fun a => law B (c a) (r a) m hb (hc a) (hr a) pos (room a) (fit a),
    fun a => law_moments B (c a) (r a) m hb (hc a) (hr a) pos (room a) (fit a)⟩

def joint {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (W : X → Y → ℝ) :=
  ∑ x, p x * ∑ y, W x y *
    (log (W x y / out p W y) - information p W)^2

def possible {X Y : Type*} [Fintype X] [Fintype Y] (W : X → Y → ℝ) (v : ℝ) :=
  ∃ p, Prob p ∧ information p W = capacity W ∧ joint p W = v

private lemma common {J : Type*} [Fintype J] [Nonempty A] (B : ℚ)  (c r : A → I → ℚ)
    (L : A → Law J) (hl : ∀ a, (L a).mean = log B ∧
      variance (L a) (log B) = target (c a) (r a)) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : A → Fin n → ℚ),
     (∀ a, (L a).Carries (W a)) ∧ (∀ z, Prob (Law.channel W z)) ∧ capacity (Law.channel W) = log B ∧
     (∀ p, Prob p → information p (Law.channel W) = log B → out p (Law.channel W) = Law.uniform n) ∧
     ∀ v, possible (Law.channel W) v ↔
       ∃ u, Prob u ∧ (∑ a, u a * target (c a) (r a)) = v := by
  obtain ⟨n,hn,W,carry,cap,centered,allmix⟩ := Law.realization L (fun a => (hl a).1)
  have moments (p : A × Fin n → ℝ) (hp : Prob p)
      (opt : information p (Law.channel W) = log B) :
      joint p (Law.channel W) = ∑ a, Law.mixed p a * target (c a) (r a) := by
    have output := (centered p hp).mp opt
    unfold joint
    rw [opt,output]
    have mix := Law.mixture carry p (fun t => (log t - log B)^2)
    calc
      _ = ∑ a, Law.mixed p a * variance (L a) (log B) := by
        simpa only [Law.uniform,variance,one_div, div_inv_eq_mul,mul_comm (n:ℝ)] using mix
      _ = _ := sum_congr rfl fun a _ => congrArg (fun v => Law.mixed p a*v) (hl a).2
  refine ⟨n,hn,W,carry,?_,cap,fun p hp => (centered p hp).mp,?_⟩
  · intro z
    refine ⟨fun y => (carry z.1).prob.1 (y+z.2),?_⟩
    exact (Fintype.sum_equiv (Equiv.addRight z.2) _ (fun j => (W z.1 j : ℝ))
      (fun _ => rfl)).trans (carry z.1).prob.2
  intro v
  constructor
  · rintro ⟨p,hp,e,h⟩
    exact ⟨Law.mixed p,Law.mixed_prob hp,(moments p hp (e.trans cap)).symm.trans h⟩
  rintro ⟨u,hu,eq⟩
  obtain ⟨hp,op,id⟩ := allmix u hu
  refine ⟨Law.prior n u,hp,op.trans cap.symm,?_⟩
  rw [moments _ hp op,id,eq]

/-- All and only the convex combinations of the prescribed targets occur
at capacity on one finite stochastic matrix with rational entries. -/
theorem prescribe_channel [Nonempty A] (B : ℚ) (hb : 1 < B) (c r : A → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : A → Fin n → ℚ),
     (∀ z, Prob (Law.channel W z)) ∧ capacity (Law.channel W) = log B ∧
     (∀ p, Prob p → information p (Law.channel W) = log B → out p (Law.channel W) = Law.uniform n) ∧
     ∀ v, possible (Law.channel W) v ↔
       ∃ u, Prob u ∧ (∑ a, u a * target (c a) (r a)) = v := by
  obtain ⟨L,hl⟩ := prescribe B hb c r hc hr
  obtain ⟨n,hn,W,_,answer⟩ := common B c r L hl
  exact ⟨n,hn,W,answer⟩

private lemma two_weights (g : Bool → ℝ) (h : g false ≤ g true) (v : ℝ) :
    (∃ u, Prob u ∧ (∑ a, u a * g a) = v) ↔ v ∈ Set.Icc (g false) (g true) := by
  constructor
  · rintro ⟨u,hp,eq⟩
    rw [← eq]
    have s := hp.2
    rw [Fintype.sum_bool] at s
    rw [Fintype.sum_bool]
    constructor
    · nlinarith only [congrArg (fun x => x * g false) s,
        mul_le_mul_of_nonneg_left h (hp.1 true)]
    nlinarith only [congrArg (fun x => x * g true) s,
      mul_le_mul_of_nonneg_left h (hp.1 false)]
  rintro ⟨lo,hi⟩
  rcases h.eq_or_lt with he|lt
  · refine ⟨fun i => if i then 0 else 1,⟨?_,by simp⟩,?_⟩
    · intro i
      cases i <;> norm_num
    simp
    linarith
  let t := (v - g false)/(g true - g false)
  have dn := sub_pos.mpr lt
  have a : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) dn.le
  have b : t ≤ 1 := (div_le_one dn).mpr (by linarith)
  refine ⟨fun i => if i then t else 1-t,⟨?_,by simp⟩,?_⟩
  · intro i
    cases i
    · exact sub_nonneg.mpr b
    exact a
  simp
  unfold t
  field_simp
  ring

/-- Prescribing exactly the interval of variances of the actual
information density, with no restriction on the optimizing priors. -/
theorem prescribe_interval (B : ℚ) (hb : 1 < B) (c r : Bool → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i)
    (h : target (c false) (r false) ≤ target (c true) (r true)) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : Bool → Fin n → ℚ),
     (∀ z, Prob (Law.channel W z)) ∧ capacity (Law.channel W) = log B ∧
     (∀ p, Prob p → information p (Law.channel W) = log B → out p (Law.channel W) = Law.uniform n) ∧
     ∀ v, possible (Law.channel W) v ↔
       v ∈ Set.Icc (target (c false) (r false)) (target (c true) (r true)) := by
  obtain ⟨n,hn,W,prob,cap,fixed,all⟩ := prescribe_channel B hb c r hc hr
  exact ⟨n,hn,W,prob,cap,fixed,fun v =>
    (all v).trans (two_weights (fun a => target (c a) (r a)) h v)⟩

/-- Equality in the reciprocal budget forces each frequency slot to be
occupied, independently of how the histogram was constructed. -/
theorem full_row {n : ℕ} [NeZero n] {W : Fin n → ℚ} {L : Law I}
    (h : L.Carries W) (eq : ∑ i, L.p i / L.r i = 1) : ∀ j, 0 < W j := by
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  let score := fun j => (W j : ℝ) * ((n:ℝ)*W j)⁻¹
  have total : ∑ j, score j = 1 := by
    refine (h.2 (fun t => t⁻¹)).trans ?_
    simp_rw [← div_eq_mul_inv]
    exact_mod_cast eq
  have bound (j) : score j ≤ 1/n := by
    unfold score
    by_cases zero : W j = 0
    · simp [zero]
    have hn : (W j:ℝ) ≠ 0 := by exact_mod_cast zero
    exact le_of_eq (by field_simp)
  intro j
  apply lt_of_le_of_ne (h.1 j)
  intro zero
  have strict : score j < 1/n := by
    simp only [score,← zero,Rat.cast_zero,zero_mul]
    positivity
  have less := sum_lt_sum (s := univ) (f := score) (g := fun _ => 1/(n:ℝ))
    (fun i _ => bound i) ⟨j,mem_univ _,strict⟩
  rw [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne'] at less
  exact lt_irrefl _ less

private def flip (B : ℚ) (L : Law I) := ∑ i, L.p i / (B^2 / L.r i)

private lemma bridge_mix (x y : ℚ) (hx : x ≤ 1) (hy : 1 ≤ y) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*x + t*y = 1 := by
  rcases hx.eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simp [h]⟩
  have dn := sub_pos.mpr (h.trans_le hy)
  refine ⟨(1-x)/(y-x),div_nonneg (by linarith) dn.le,(div_le_one dn).mpr (by linarith),?_⟩
  field_simp
  ring

private lemma recenter (B : ℚ) {J : Type*} [Fintype J] (D : Law J) :
    (∑ i, (D.p i:ℝ)*(log (D.r i:ℝ)-log B)) = D.mean - log B := by
  have sumD : ∑ i, (D.p i:ℝ) = 1 := by exact_mod_cast D.unit
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sumD,one_mul,Law.mean]

private lemma fill (B : ℚ) (L : Law I) (hb : 1 < B)
    (hi : 1 ≤ flip B L) (hm : L.mean = log B) :
    ∃ V : Law (I × Bool), V.mean = log B ∧ variance V (log B) = variance L (log B) ∧
                         (∑ i, V.p i / V.r i) = 1 := by
  obtain ⟨t,tn,tu,fit⟩ := bridge_mix _ _ L.fit hi
  have pos : 0 < B := by linarith
  let p := fun z : I × Bool => if z.2 then (1-t)*L.p z.1 else t*L.p z.1
  let r := fun z : I × Bool => if z.2 then L.r z.1 else B^2/L.r z.1
  have occ : (∑ z, p z / r z) = 1 := by
    unfold flip at fit
    rw [Fintype.sum_prod_type]
    simp only [p,r,Fintype.sum_bool,if_true, Bool.false_eq_true,if_false,sum_add_distrib,
      mul_div_assoc,← mul_sum]
    exact fit
  let V : Law (I × Bool) :=
    { p := p
      r := r
      nonneg := fun z => by
        unfold p
        split
        · exact mul_nonneg (sub_nonneg.mpr tu) (L.nonneg _)
        exact mul_nonneg tn (L.nonneg _)
      unit := by
        rw [Fintype.sum_prod_type]
        simp only [p,Fintype.sum_bool, if_true,Bool.false_eq_true,if_false,sum_add_distrib,
          ← mul_sum,L.unit]
        ring
      pos := fun z => by
        unfold r
        split
        · exact L.pos _
        exact div_pos (pow_pos pos 2) (L.pos _)
      fit := occ.le }
  have eq (i : I) : log ((B^2/L.r i:ℚ):ℝ) = 2*log B - log (L.r i:ℝ) := by
    have a : (0:ℝ) < B := by exact_mod_cast pos
    have b : (0:ℝ) < (L.r i:ℝ) := by exact_mod_cast L.pos i
    push_cast
    rw [log_div (by positivity) b.ne',log_pow]
    norm_num
  have mean (i : I) :
      ∑ b, (p (i,b):ℝ)*(log (r (i,b):ℝ)-log B) =
      (1-2*(t:ℝ))*((L.p i:ℝ)*(log (L.r i:ℝ)-log B)) := by
    simp only [Fintype.sum_bool,p,r,if_true,Bool.false_eq_true,if_false,eq]
    push_cast
    ring
  have var (i : I) :
      ∑ b, (p (i,b):ℝ)*(log (r (i,b):ℝ)-log B)^2 =
      (L.p i:ℝ)*(log (L.r i:ℝ)-log B)^2 := by
    simp only [Fintype.sum_bool,p,r,if_true,Bool.false_eq_true,if_false,eq]
    push_cast
    ring
  refine ⟨V,?_,?_,occ⟩
  · apply sub_eq_zero.mp
    rw [← recenter B V,Fintype.sum_prod_type]
    simp only [V,mean,← mul_sum,recenter B L,hm,sub_self,mul_zero]
  unfold variance
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => var i

open Filter

private lemma enough (B c r : ℚ) (hb : 1 < B) (hc : 0 < c) (hr : 1 < r) (start : ℕ) :
    ∃ m : ℕ, start ≤ m ∧ 0 < m ∧ B*m*(m+1:ℚ) ≤ c*r^m := by
  have hp : (0:ℚ)<B := by linarith
  have bp : (0:ℝ)<B := by exact_mod_cast hp
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have rp : (1:ℝ)<r := by exact_mod_cast hr
  have step := tendsto_pow_const_div_const_pow_of_one_lt 2 rp
  have below := step.eventually (gt_mem_nhds
    (show (0:ℝ)< (c:ℝ)/(2*B) by positivity))
  obtain ⟨m,le,gt,sm⟩ := ((eventually_ge_atTop start).and
    ((eventually_gt_atTop 0).and below)).exists
  have sm' : (m:ℝ)^2 / (r:ℝ)^m < (c:ℝ)/(2*B) := sm
  have mm : 1 ≤ (m:ℝ) := by exact_mod_cast gt
  have rr : 0 < (r:ℝ) := by linarith
  have res := (div_lt_div_iff₀ (pow_pos rr _) (by positivity)).mp sm'
  have cmp : (B:ℝ)*m*((m:ℝ)+1) ≤ (c:ℝ)*r^m := by
    nlinarith only [res,mul_nonneg (mul_nonneg bp.le (Nat.cast_nonneg m)) (sub_nonneg.mpr mm)]
  exact ⟨m,le,gt,by exact_mod_cast cmp⟩

private lemma law_positive (B : ℚ) (hb : 1 < B) (c r : I → ℚ)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i)
    (nonzero : 0 < target c r) :
    ∃ V : Law (Option (I × Bool) × Bool),
      V.mean = log B ∧ variance V (log B) = target c r ∧ (∑ i, V.p i/V.r i) = 1 := by
  have witness : ∃ i, 0 < c i ∧ 1 < r i := by
    by_contra! h
    have zero : target c r = 0 := by
      apply sum_eq_zero
      intro i _
      rcases (hc i).eq_or_lt with q|q
      · simp [← q]
      simp [le_antisymm (h i q) (hr i)]
    exact nonzero.ne' zero
  obtain ⟨i,ci,ri⟩ := witness
  have dn := sub_pos.mpr hb
  obtain ⟨K,big⟩ := exists_nat_gt
    (max (∑ j, c j) ((∑ j, c j*(r j-1))/(B-1)))
  obtain ⟨m,km,hm,dominates⟩ := enough B _ _ hb ci ri K
  have km' : (K:ℚ) ≤ m := by exact_mod_cast km
  have room : (∑ i, c i) ≤ m := ((max_lt_iff.mp big).1.le.trans km')
  have budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1) := by
    apply (div_le_iff₀ dn).mp
    exact (max_lt_iff.mp big).2.le.trans (km'.trans (by linarith))
  let L := law B c r m hb hc hr hm room budget
  have eq := law_moments B c r m hb hc hr hm room budget
  have bp : (0:ℚ)<B := by linarith
  have pos : (0:ℚ)<m := by exact_mod_cast hm
  have high : 1 ≤ flip B L := by
    have single : 1 ≤ L.p (some (i,true))/(B^2/L.r (some (i,true))) := by
      change 1 ≤ c i / ((m:ℚ)*(m+1)) / (B^2/(B*(r i)^m))
      have rp : 0 < r i := by linarith
      field_simp
      linarith only [dominates]
    refine single.trans (single_le_sum (f:=fun a => L.p a / (B^2/L.r a)) ?_ (mem_univ _))
    exact fun j _ => div_nonneg (L.nonneg j) (div_nonneg (sq_nonneg _) (L.pos _).le)
  obtain ⟨V,mean,va,full⟩ := fill B L hb high eq.1
  exact ⟨V,mean,va.trans eq.2,full⟩

/-- Strictly positive entries suffice when the lower endpoint is positive. -/
theorem positive_interval (B : ℚ) (hb : 1 < B) (c r : Bool → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i)
    (low : 0 < target (c false) (r false))
    (h : target (c false) (r false) ≤ target (c true) (r true)) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : Bool → Fin n → ℚ),
     (∀ z, Prob (Law.channel W z)) ∧ (∀ x y, 0 < Law.channel W x y) ∧
     capacity (Law.channel W) = log B ∧
     (∀ p, Prob p → information p (Law.channel W) = log B → out p (Law.channel W) = Law.uniform n) ∧
     ∀ v, possible (Law.channel W) v ↔
       v ∈ Set.Icc (target (c false) (r false)) (target (c true) (r true)) := by
  have pos (i : Bool) : 0 < target (c i) (r i) := by
    cases i
    · exact low
    exact low.trans_le h
  choose L mean var full using fun i => law_positive B hb (c i) (r i) (hc i) (hr i) (pos i)
  obtain ⟨n,hn,W,carry,prob,cap,fixed,all⟩ :=
    common B c r L (fun i => ⟨mean i,var i⟩)
  refine ⟨n,hn,W,prob,?_,cap,fixed,fun v =>
    (all v).trans (two_weights (fun a => target (c a) (r a)) h v)⟩
  intro x y
  unfold Law.channel
  exact_mod_cast full_row (carry x.1) (full x.1) (y+x.2)

/-- The zero endpoint is impossible at positive capacity for a positive
matrix, without any rationality assumption. -/
theorem zero_impossible {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : X → Y → ℝ) (rows : ∀ x, Prob (W x)) (full : ∀ x y, 0 < W x y)
    (positive : 0 < capacity W) : ¬ possible W 0 := by
  rintro ⟨p,hp,op,v⟩
  obtain ⟨x,hx⟩ : ∃ x, 0 < p x := by
    by_contra! h
    have e := sum_nonpos (s := (univ : Finset X)) (f := p) (fun i _ => h i)
    exact (by norm_num : ¬(1:ℝ) ≤ 0) (hp.2 ▸ e)
  let q := out p W
  have qp (y : Y) : 0 < q y := by
    exact (mul_pos hx (full x y)).trans_le
      (single_le_sum (f:=fun i => p i * W i y) (fun i _ =>
        mul_nonneg (hp.1 _) (full i y).le) (mem_univ x))
  let err := fun i y => W i y * (log (W i y/q y) - information p W)^2
  have nonneg (i) (y) : 0 ≤ err i y := mul_nonneg (full i y).le (sq_nonneg _)
  have each (y) : q y < W x y := by
    have all : p x * (∑ j, err x j) ≤ (0:ℝ) := by
      rw [← v]
      exact single_le_sum (f:=fun i => p i * ∑ j, err i j) (fun i _ =>
        mul_nonneg (hp.1 _) (sum_nonneg fun j _ => nonneg i j)) (mem_univ x)
    have one : err x y ≤ 0 :=
      (single_le_sum (f:=err x) (fun j _ => nonneg x j) (mem_univ _)).trans
        (nonpos_of_mul_nonpos_right all hx)
    have same := (mul_eq_zero.mp (le_antisymm one (nonneg x y))).resolve_left (full x y).ne'
    have logs := sub_eq_zero.mp (sq_eq_zero_iff.mp same)
    by_contra! le
    have down := log_nonpos (div_pos (full x y) (qp y)).le ((div_le_one (qp y)).mpr le)
    linarith
  have lt := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => each y)
  have one : ∑ y, q y = 1 := (out_prob hp rows).2
  rw [one,(rows x).2] at lt
  exact lt_irrefl _ lt

end
end Extensions.Prescribe
