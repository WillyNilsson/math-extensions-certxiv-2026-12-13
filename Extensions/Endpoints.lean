import Extensions.Prescribe
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Sum

/-! The converse for rational matrix entries and a rational optimizing
output. A rational linear projection preserves the support of a fixed
prior. Extrapolation inside the same fiber preserves each extreme value. -/
namespace Extensions.Endpoints
open Finset Real Laws Prescribe
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A rational linear functional can preserve strict positivity on any
specified finite list of positive reals. -/
theorem positive_projection (v : X → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 < f (v i) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let B : Module.Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let g := fun i (z : I → ℝ) => Finsupp.linearCombination ℚ z (B.repr (v i))
  have cg (i : X) : Continuous (g i) := by
    unfold g
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  let U := ⋂ i, {z : I → ℝ | 0 < g i z}
  have op : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cg i)
  have incl : (fun i => B i) ∈ U := by
    refine Set.mem_iInter.mpr fun i => ?_
    change 0 < Finsupp.linearCombination ℚ B (B.repr (v i))
    rw [B.linearCombination_repr]
    exact hv _
  let f := fun (_ : I) (x : ℚ) => (x:ℝ)
  have dense : DenseRange (Pi.map f) := DenseRange.piMap (fun i => Rat.denseRange_cast)
  obtain ⟨z,hz⟩ := dense.exists_mem_open op ⟨_,incl⟩
  refine ⟨B.constr ℚ z,?_⟩
  intro i
  have pos : 0 < g i (Pi.map f z) := Set.mem_iInter.mp hz i
  have eq : ((B.constr ℚ z (v i) : ℚ) : ℝ) = g i (Pi.map f z) := by
    simp [Module.Basis.constr_apply,Finsupp.linearCombination_apply,g,Finsupp.sum,
      Pi.map,f,Rat.smul_def]
  rw [← eq] at pos
  exact_mod_cast pos

def castW (W : X → Y → ℚ) (x : X) (y : Y) := (W x y : ℝ)
def lift (p : X → ℚ) (x : X) := (p x : ℝ)

omit [Fintype Y] in
/-- Rationalizing an input preserves both its support and its rational output. -/
theorem rational_input (p : X → ℝ) (hp : Prob p) (W : X → Y → ℚ)
    (q : Y → ℚ) (outp : out p (castW W) = lift q) :
    ∃ a : X → ℚ, Prob (lift a) ∧ out (lift a) (castW W) = lift q ∧
       ∀ x, a x = 0 ↔ p x = 0 := by
  let v : Option {x // 0 < p x} → ℝ := fun i => Option.elim i 1 (fun x => p x.val)
  have hv : ∀ i, 0 < v i := by
    rintro (_|x)
    · exact zero_lt_one
    exact x.property
  obtain ⟨f,h⟩ := positive_projection v hv
  have one : 0 < f 1 := h none
  let a := fun x => f (p x) / f 1
  have positive (x : X) (e : 0 < p x) : 0 < a x := div_pos (h (some ⟨x,e⟩)) one
  have zero (x : X) (e : p x = 0) : a x = 0 := by simp [a,e]
  refine ⟨a,⟨?_,?_⟩,?_,?_⟩
  · intro x
    unfold lift
    rcases (hp.1 x).eq_or_lt with e|e
    · simp [zero x e.symm]
    exact_mod_cast (positive x e).le
  · have eq : ∑ x, a x = 1 := by
      simp only [a,div_eq_mul_inv,← sum_mul,← map_sum,hp.2,mul_inv_cancel₀ one.ne']
    unfold lift
    exact_mod_cast eq
  · funext y
    have e : ∑ x, (W x y) • p x = (q y:ℝ) := by
      have b := congrFun outp y
      simpa only [out,castW,lift,Rat.smul_def,mul_comm] using b
    have e' : ∑ x, (W x y) • p x = (q y) • (1:ℝ) := by rw [e,Rat.smul_def,mul_one]
    have lin := congrArg f e'
    rw [map_sum,map_smul] at lin
    simp only [map_smul,smul_eq_mul] at lin
    have actual : ∑ x, a x * W x y = q y := by
      calc
        _ = (∑ x, W x y * f (p x))*(f 1)⁻¹ := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i _
          unfold a
          ring
        _ = _ := by rw [lin,mul_assoc,mul_inv_cancel₀ one.ne',mul_one]
    unfold out lift castW
    exact_mod_cast actual
  intro x
  exact ⟨fun e => le_antisymm (le_of_not_gt (fun t => (positive x t).ne' e)) (hp.1 x),zero x⟩

private def move (p a : X → ℝ) (t : ℝ) := fun x => p x + t*(p x-a x)

private lemma extrapolate (p a : X → ℝ) (hp : Prob p) (ha : Prob a)
    (keep : ∀ i, p i = 0 → a i = 0) : ∃ t, 0 < t ∧ Prob (move p a t) := by
  classical
  let S := univ.filter (fun i => 0 < p i)
  have ex : S.Nonempty := by
    by_contra h
    have z : ∑ i, p i ≤ 0 := sum_nonpos fun i _ =>
      le_of_not_gt (fun e => h ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    rw [hp.2] at z
    linarith
  obtain ⟨x,hx,small⟩ := exists_min_image S p ex
  have pos := (mem_filter.mp hx).2
  refine ⟨p x,pos,?_,?_⟩
  · intro i
    rcases (hp.1 i).eq_or_lt with h|h
    · simp [move,keep i h.symm,← h]
    have hi : a i ≤ 1 := (single_le_sum (f:=a) (fun j _ => ha.1 j) (mem_univ _)).trans_eq ha.2
    have b := small i (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold move
    nlinarith only [b,mul_le_mul_of_nonneg_left hi pos.le,mul_nonneg pos.le h.le]
  unfold move
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hp.2,ha.2]
  ring

private lemma move_score (p a score : X → ℝ) (t : ℝ) :
    (∑ i, move p a t i * score i) =
    (∑ i, p i * score i) + t*((∑ i, p i * score i)-(∑ i, a i * score i)) := by
  simp only [move,add_mul,mul_assoc,sub_mul,sum_add_distrib,← mul_sum,sum_sub_distrib]

/-- Every input mutual information is bounded above by the supremum.
Use the uniform reference for an independent finite upper bound. -/
theorem information_le [Nonempty Y] (W : X → Y → ℝ) (rows : ∀ i, Prob (W i))
    {p : X → ℝ} (hp : Prob p) : information p W ≤ capacity W := by
  classical
  let d : ℝ := Fintype.card Y
  have dn : 0 < d := by unfold d; positivity
  let q := fun _ : Y => 1/d
  have pos (i : Y) : 0 < q i := div_pos one_pos dn
  have one : Prob q := by
    refine ⟨fun i => (pos i).le,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ dn.ne'
  let u : {p : X → ℝ // Prob p} := ⟨p,hp⟩
  let g := fun a : {p : X → ℝ // Prob p} => information a.val W
  let upper := ∑ x, |rowD q (W x)|
  have bound : ∀ a, g a ≤ upper := by
    intro a
    have nn : 0 ≤ rowD q (out a.val W) := by
      by_cases h : out a.val W = q
      · rw [h]
        unfold rowD
        apply le_of_eq
        symm
        exact sum_eq_zero fun j _ => by rw [div_self (pos j).ne',log_one,mul_zero]
      exact (strict_kl (out_prob a.property rows) one pos h).le
    apply (le_add_of_nonneg_right nn).trans
    unfold g
    rw [center a.property rows q pos]
    apply sum_le_sum
    intro i _
    have hi : a.val i ≤ 1 :=
      (single_le_sum (f:=a.val) (fun j _ => a.property.1 j) (mem_univ _)).trans_eq a.property.2
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (a.property.1 i)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hi)
  exact le_ciSup (show BddAbove (Set.range g) from ⟨upper,Set.forall_mem_range.mpr bound⟩) u

/-- A support-preserving displacement inside the output fiber of an
extreme optimizer leaves the information variance unchanged. -/
theorem stationary [Nonempty Y] (W : X → Y → ℝ) (rows : ∀ i, Prob (W i))
    (p a : X → ℝ) (hp : Prob p) (ha : Prob a)
    (keep : ∀ i, p i = 0 → a i = 0) (same : out a W = out p W)
    (opt : information p W = capacity W)
    (edge : (∀ v, possible W v → joint p W ≤ v) ∨ (∀ v, possible W v → v ≤ joint p W)) :
    information a W = capacity W ∧ joint a W = joint p W := by
  obtain ⟨t,ht,legal⟩ := extrapolate p a hp ha keep
  have fixed : out (move p a t) W = out p W := by
    funext y
    have e := move_score p a (fun i => W i y) t
    change out (move p a t) W y = out p W y + t * (out p W y - out a W y) at e
    simpa [same] using e
  have aff : information (move p a t) W =
      information p W + t*(information p W-information a W) := by
    unfold information
    rw [fixed,same]
    exact move_score _ _ (fun i => rowD (out p W) (W i)) t
  have le := information_le W rows legal
  have equal : information a W = capacity W := by
    apply le_antisymm (information_le W rows ha)
    by_contra! less
    have gt := mul_pos ht (sub_pos.mpr less)
    rw [opt] at aff
    linarith
  have opt2 : information (move p a t) W = capacity W := by
    rw [aff,opt,equal,sub_self,mul_zero,add_zero]
  have line : joint (move p a t) W = joint p W + t*(joint p W-joint a W) := by
    unfold joint
    rw [fixed,same,opt,opt2,equal]
    exact move_score _ _ (fun x => ∑ y, W x y *
      (log (W x y/out p W y)-capacity W)^2) t
  have one : possible W (joint a W) := ⟨a,ha,equal,rfl⟩
  have two : possible W (joint (move p a t) W) := ⟨_,legal,opt2,rfl⟩
  refine ⟨equal,?_⟩
  rcases edge with lower|upper
  · apply le_antisymm _ (lower _ one)
    by_contra! less
    linarith only [mul_pos ht (sub_pos.mpr less),line,lower _ two]
  apply le_antisymm (upper _ one)
  by_contra! less
  linarith only [mul_pos ht (sub_pos.mpr less),line,upper _ two]

def Cone (v : ℝ) : Prop :=
  ∃ (I : Type) (_h : Fintype I) (c r : I → ℚ), (∀ i, 0 ≤ c i) ∧ (∀ i, 1 ≤ r i) ∧
    target c r = v

private def flip (t : ℚ) : ℚ := if 1 ≤ t then t else t⁻¹
private lemma log_flip {t : ℚ} (ht : 0 < t) :
    1 ≤ flip t ∧ (log (flip t:ℝ))^2 = (log (t:ℝ))^2 := by
  unfold flip
  split
  · exact ⟨by assumption,rfl⟩
  rename_i h
  exact ⟨(one_le_inv₀ ht).mpr (le_of_not_ge h),by simp [log_inv]⟩

private lemma in_cone {B : ℚ} (hb : 1 < B) (W : X → Y → ℚ)
    (rows : ∀ i, Prob (castW W i)) (q : Y → ℚ) (hq : ∀ j, 0 < q j)
    (a : X → ℚ) (ha : Prob (lift a)) (eq : out (lift a) (castW W) = lift q)
    (opt : information (lift a) (castW W) = log B) :
    Cone (joint (lift a) (castW W)) := by
  let c := fun z : X × Y => a z.1 * W z.1 z.2
  let r := fun z : X × Y =>
    if W z.1 z.2 = 0 then (1:ℚ) else flip (W z.1 z.2 / q z.2 / B)
  have nn (x : X) (y : Y) : 0 ≤ W x y := by
    have h : (0:ℝ) ≤ W x y := (rows x).1 y
    exact_mod_cast h
  have bp : (0:ℚ)<B := by linarith
  have pos (x : X) (y : Y) (ne : W x y ≠ 0) : 0 < W x y / q y / B :=
    div_pos (div_pos (lt_of_le_of_ne (nn _ _) (Ne.symm ne)) (hq _)) bp
  refine ⟨X × Y,inferInstance,c,r,?_,?_,?_⟩
  · rintro ⟨x,y⟩
    have h : (0:ℝ) ≤ a x := ha.1 x
    exact mul_nonneg (by exact_mod_cast h) (nn _ _)
  · rintro ⟨x,y⟩
    dsimp [r]
    split
    · exact le_rfl
    rename_i h
    exact (log_flip (pos _ _ h)).1
  unfold target joint
  rw [Fintype.sum_prod_type,eq,opt]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases ne : W i j = 0
  · simp [c,ne,castW]
  have w : (0:ℝ) < W i j := by exact_mod_cast lt_of_le_of_ne (nn _ _) (Ne.symm ne)
  have qj : (0:ℝ) < q j := by exact_mod_cast hq j
  have b : (0:ℝ) < B := by exact_mod_cast bp
  simp only [c,r,if_neg ne,(log_flip (pos i j ne)).2,castW,lift]
  push_cast
  rw [log_div (div_pos w qj).ne' b.ne',mul_assoc]

/-- Every extreme optimal variance lies in the cone if matrix entries,
the common output and the exponential of capacity are rational. -/
theorem necessary [Nonempty Y] {B : ℚ} (hb : 1 < B) (W : X → Y → ℚ)
    (rows : ∀ i, Prob (castW W i)) (q : Y → ℚ) (hq : ∀ j, 0 < q j)
    (cap : capacity (castW W) = log B)
    (fixed : ∀ p, Prob p → information p (castW W) = capacity (castW W) →
      out p (castW W) = lift q) (v : ℝ) (attained : possible (castW W) v)
    (edge : (∀ t, possible (castW W) t → v ≤ t) ∨ (∀ t, possible (castW W) t → t ≤ v)) :
    Cone v := by
  obtain ⟨p,hp,e,rfl⟩ := attained
  have same := fixed p hp e
  obtain ⟨a,ha,outa,keep⟩ := rational_input p hp W q same
  have support (i) (hi : p i = 0) : lift a i = 0 := by simp [lift,(keep i).mpr hi]
  obtain ⟨ea,eq⟩ := stationary (castW W) rows p (lift a) hp ha support
    (outa.trans same.symm) e edge
  rw [← eq]
  exact in_cone hb W rows q hq a ha outa (ea.trans cap)

private lemma common_index {u v : ℝ} (a : Cone u) (b : Cone v) :
    ∃ (I : Type) (_h : Fintype I) (c r : Bool → I → ℚ),
       (∀ k i, 0 ≤ c k i) ∧ (∀ k i, 1 ≤ r k i) ∧
       target (c false) (r false) = u ∧ target (c true) (r true) = v := by
  obtain ⟨I,hi,c,r,hc,hr,rfl⟩ := a
  obtain ⟨J,hj,d,t,hd,ht,rfl⟩ := b
  let m := fun a : Bool => if a then Sum.elim (fun _ : I => (0:ℚ)) d else Sum.elim c (fun _ : J => 0)
  let n := fun _ : Bool => Sum.elim r t
  refine ⟨I ⊕ J,inferInstance,m,n,?_,?_,?_,?_⟩
  · intro j i
    cases j <;> cases i <;> simp [m,hc,hd]
  · intro j i
    cases i <;> simp [n,hr,ht]
  · simp [target,Fintype.sum_sum_type,m,n]
  simp [target,Fintype.sum_sum_type,m,n]

/-- Existence of a finite rational matrix of the prescribed capacity
and interval, with rational positive optimal output. The Boolean flag
requires all entries of the channel itself to be positive. -/
def Realizes (B : ℚ) (u v : ℝ) (positive : Bool) : Prop :=
  ∃ (S T : Type) (_s : Fintype S) (_t : Fintype T) (_ne : Nonempty T)
    (W : S → T → ℚ) (q : T → ℚ),
      (∀ i, Prob (castW W i)) ∧ (positive = true → ∀ i j, 0 < castW W i j) ∧
      (∀ j, 0 < q j) ∧ capacity (castW W) = log B ∧
      (∀ p, Prob p → information p (castW W) = capacity (castW W) →
        out p (castW W) = lift q) ∧
      (∀ w, possible (castW W) w ↔ w ∈ Set.Icc u v)

private lemma cyclic {B : ℚ} {u v : ℝ} {positive : Bool}
    (n : ℕ) [NeZero n] (W : Bool → Fin n → ℚ)
    (rows : ∀ z, Prob (Law.channel W z))
    (full : positive = true → ∀ x y, 0 < Law.channel W x y)
    (cap : capacity (Law.channel W) = log B)
    (fixed : ∀ p, Prob p → information p (Law.channel W) = log B →
      out p (Law.channel W) = Law.uniform n)
    (all : ∀ w, possible (Law.channel W) w ↔ w ∈ Set.Icc u v) : Realizes B u v positive := by
  have pos : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  let A := fun (x : Bool × Fin n) (y : Fin n) => W x.1 (y+x.2)
  refine ⟨Bool × Fin n,Fin n,inferInstance,inferInstance,inferInstance,A,
    fun _ => 1/n,rows,full,fun _ => div_pos one_pos pos,cap,?_,all⟩
  intro p hp opt
  exact (fixed p hp (opt.trans cap)).trans (by funext; simp [lift,Law.uniform])

/-- Characterization of all variance intervals for this channel class,
with the strictly positive variant in the same statement. -/
theorem classification {B : ℚ} (hb : 1 < B) (u v : ℝ) (h : u ≤ v) (positive : Bool) :
    Realizes B u v positive ↔ Cone u ∧ Cone v ∧ (positive = true → 0 < u) := by
  constructor
  · rintro ⟨S,T,hs,ht,ne,W,q,rows,full,hq,cap,fixed,interval⟩
    have low := (interval u).mpr ⟨le_rfl,h⟩
    have high := (interval v).mpr ⟨h,le_rfl⟩
    have a := necessary hb W rows q hq cap fixed u low
      (Or.inl fun w e => ((interval w).mp e).1)
    have b := necessary hb W rows q hq cap fixed v high
      (Or.inr fun w e => ((interval w).mp e).2)
    refine ⟨a,b,?_⟩
    intro strict
    have pos : 0 < capacity (castW W) := cap.symm ▸ log_pos (by exact_mod_cast hb)
    have nn : 0 ≤ u := by
      obtain ⟨I,hi,c,r,hc,_,rfl⟩ := a
      exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hc i) (sq_nonneg _)
    exact lt_of_le_of_ne nn fun e => zero_impossible _ rows (full strict) pos (e.symm ▸ low)
  rintro ⟨a,b,g⟩
  obtain ⟨I,hi,c,r,hc,hr,rfl,rfl⟩ := common_index a b
  cases positive
  · obtain ⟨n,hn,W,prob,cap,fixed,all⟩ := prescribe_interval B hb c r hc hr h
    exact cyclic n W prob (fun e => by contradiction) cap fixed all
  obtain ⟨n,hn,W,prob,full,cap,fixed,all⟩ := positive_interval B hb c r hc hr (g rfl) h
  exact cyclic n W prob (fun _ => full) cap fixed all

end
end Extensions.Endpoints
