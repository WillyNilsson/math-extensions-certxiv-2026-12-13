import Extensions.Certificate
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! A finite partition inequality for a single optional vertex.
We use real scores. In the graph application the score of a nonempty
block A is k plus the number of edges internal to A, while the
additional nonnegative weight is the number of helper spokes. -/

namespace Extensions.Partition
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V]
variable {A B S : Finset V} {P Q H : Finset (Finset V)}

def region (P : Finset (Finset V)) := P.biUnion id

structure Good (P : Finset (Finset V)) : Prop where
  live : ∀ A ∈ P, A.Nonempty
  unique : ∀ A ∈ P, ∀ B ∈ P, ∀ v ∈ A, v ∈ B → A = B

def parts (P : Finset (Finset V)) (S : Finset V) : Prop := Good P ∧ region P = S

lemma in_region {v : V} : v ∈ region P ↔ ∃ A ∈ P, v ∈ A := by
  simp [region]

lemma inside (h : A ∈ P) : A ⊆ region P :=
  fun _ hv => in_region.mpr ⟨A,h,hv⟩

lemma subregion (h : H ⊆ P) : region H ⊆ region P := by
  intro v hv
  obtain ⟨A,hA,hv⟩ := in_region.mp hv
  exact inside (h hA) hv

omit [DecidableEq V] in
lemma subgood (h : Good P) (hs : H ⊆ P) : Good H :=
  ⟨fun _ hA => h.live _ (hs hA),
   fun _ hA _ hB => h.unique _ (hs hA) _ (hs hB)⟩

omit [DecidableEq V] in
lemma single_good (h : A.Nonempty) : Good {A} := by
  constructor
  · simpa only [mem_singleton, forall_eq] using h
  · simp

lemma single_region (A : Finset V) : region {A} = A := by
  simp [region]

lemma good_disjoint (h : Good P) (ha : A ∈ P) (hs : H ⊆ P)
    (hx : A ∉ H) : Disjoint A (region H) := by
  apply disjoint_left.mpr
  intro v hv hm
  obtain ⟨C,hC,hvC⟩ := in_region.mp hm
  have he := h.unique A ha C (hs hC) v hv hvC
  exact hx (he.symm ▸ hC)

lemma replace_parts (h : parts P S) (hs : H ⊆ P)
    (hq : parts Q (region H)) :
    parts ((P \ H) ∪ Q) S ∧ Disjoint (P \ H) Q := by
  have cross : ∀ A ∈ P \ H, ∀ B ∈ Q, Disjoint A B := by
    intro A ha B hb
    have sub : B ⊆ region H := hq.2 ▸ inside hb
    exact (good_disjoint h.1 (mem_sdiff.mp ha).1 hs (mem_sdiff.mp ha).2).mono_right sub
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro A ha
    rcases mem_union.mp ha with ha|ha
    · exact h.1.live A (mem_sdiff.mp ha).1
    exact hq.1.live A ha
  · intro A ha B hb v hv hw
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact h.1.unique A (mem_sdiff.mp ha).1 B (mem_sdiff.mp hb).1 v hv hw
    · exact False.elim (disjoint_left.mp (cross A ha B hb) hv hw)
    · exact False.elim (disjoint_left.mp (cross B hb A ha) hw hv)
    · exact hq.1.unique A ha B hb v hv hw
  · have eq : ∀ P Q : Finset (Finset V), region (P ∪ Q) = region P ∪ region Q := by
      intro P Q
      simp [region, union_biUnion]
    rw [eq, hq.2, ← eq, sdiff_union_of_subset hs, h.2]
  · apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨v,hv⟩ := hq.1.live A hb
    exact disjoint_left.mp (cross A ha A hb) hv hv

def Best (f : Finset V → ℝ) (P : Finset (Finset V)) (S : Finset V) : Prop :=
  parts P S ∧ ∀ Q, parts Q S → (∑ A ∈ Q, f A) ≤ ∑ A ∈ P, f A

lemma optimum_sub (f : Finset V → ℝ)
    (h : Best f P S) (hs : H ⊆ P) : Best f H (region H) := by
  refine ⟨⟨subgood h.1.1 hs, rfl⟩, ?_⟩
  intro Q hQ
  obtain ⟨new,dis⟩ := replace_parts h.1 hs hQ
  have step := h.2 _ new
  rw [sum_union dis] at step
  have e := sum_sdiff hs (f := f)
  linarith

lemma exists_best (f : Finset V → ℝ) (h : parts P S) :
    ∃ Q, Best f Q S ∧ ∀ H, Best f H S → Q.card ≤ H.card := by
  classical
  let choices := (S.powerset.powerset).filter (fun Q => parts Q S)
  have hc : ∀ Q, Q ∈ choices ↔ parts Q S := by
    intro Q
    simp only [choices, mem_filter, mem_powerset, and_iff_right_iff_imp]
    intro hQ A hA
    exact mem_powerset.mpr (hQ.2 ▸ inside hA)
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image choices (fun Q => ∑ A ∈ Q, f A)
    ⟨P,(hc P).mpr h⟩
  let opt := choices.filter (fun W => Best f W S)
  have hb : ∀ W, W ∈ opt ↔ Best f W S := by
    intro W
    simp only [opt, mem_filter, hc, and_iff_right_iff_imp]
    exact fun hb => hb.1
  have best : Best f Q S := ⟨(hc Q).mp hQ, fun W hw => hmax W ((hc W).mpr hw)⟩
  obtain ⟨W,hw,hmin⟩ := exists_min_image opt card ⟨Q,(hb Q).mpr best⟩
  exact ⟨W, (hb W).mp hw, fun U hu => hmin U ((hb U).mpr hu)⟩

/-- Only intersecting pairs need to satisfy the supermodular inequality. -/
def Intersecting (f : Finset V → ℝ) : Prop :=
  ∀ A B, (A ∩ B).Nonempty → f A + f B ≤ f (A ∪ B) + f (A ∩ B)

private lemma region_insert (A : Finset V) (P : Finset (Finset V)) :
    region (insert A P) = A ∪ region P := by
  simp [region, biUnion_insert]

lemma union_gain (f : Finset V → ℝ) (hf : Intersecting f) (A : Finset V)
    (h : Good P) (hit : ∀ B ∈ P, (A ∩ B).Nonempty) :
    f A + ∑ B ∈ P, f B ≤ f (A ∪ region P) + ∑ B ∈ P, f (A ∩ B) := by
  induction P using Finset.induction_on with
  | empty => simp [region]
  | @insert B P hB ih =>
    have sub := subset_insert B P
    have d := good_disjoint h (mem_insert_self B P) sub hB
    have eq : (A ∪ region P) ∩ B = A ∩ B := by
      ext x
      simp only [mem_inter, mem_union]
      have hd : x ∈ B → x ∈ region P → False := fun hx hy => disjoint_left.mp d hx hy
      tauto
    have step := hf (A ∪ region P) B (eq.symm ▸ hit B (mem_insert_self B P))
    rw [eq] at step
    have prev := ih (subgood h sub) (fun C hC => hit C (sub hC))
    rw [sum_insert hB, sum_insert hB, region_insert, union_comm B (region P), ← union_assoc]
    linarith

/-- The nonempty intersections partition the region, without collisions. -/
lemma split_parts (f : Finset V → ℝ)
    (g : Good H) (hit : ∀ B ∈ H, (A ∩ B).Nonempty) (cov : A ⊆ region H) :
    ∃ Q, parts Q A ∧ ∑ B ∈ Q, f B = ∑ B ∈ H, f (A ∩ B) := by
  let fn := fun B => A ∩ B
  have gh : Good (H.image fn) := by
    constructor
    · intro B hb
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
      exact hit C hC
    · intro B hb C hc v hv hw
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hc
      exact congrArg fn (g.unique B hB C hC v (mem_inter.mp hv).2 (mem_inter.mp hw).2)
  have rg : region (H.image fn) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hb,hm⟩ := in_region.mp hx
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
      exact (mem_inter.mp hm).1
    intro hx
    obtain ⟨B,hb,hm⟩ := in_region.mp (cov hx)
    exact in_region.mpr ⟨fn B, mem_image_of_mem fn hb, mem_inter.mpr ⟨hx,hm⟩⟩
  have inj : Set.InjOn fn (H : Set (Finset V)) := by
    intro B hB C hC he
    obtain ⟨v,hv⟩ := hit B hB
    have hw : v ∈ fn C := he ▸ (show v ∈ fn B from hv)
    exact g.unique B hB C hC v (mem_inter.mp hv).2 (mem_inter.mp hw).2
  exact ⟨_,⟨gh,rg⟩,sum_image inj⟩

private lemma split_bound (f : Finset V → ℝ) (h : Best f P S) (ha : A ∈ P)
    (g : Good H) (hit : ∀ B ∈ H, (A ∩ B).Nonempty) (cov : A ⊆ region H) :
    (∑ B ∈ H, f (A ∩ B)) ≤ f A := by
  obtain ⟨Q,hQ,eQ⟩ := split_parts f g hit cov
  have hx := optimum_sub f h (singleton_subset_iff.mpr ha)
  have dd := hx.2 Q ⟨hQ.1,hQ.2.trans (single_region A).symm⟩
  rwa [eQ,sum_singleton] at dd

/-- A bonus that cannot decrease on merging disjoint blocks. -/
def MergeBonus (b : Finset V → ℝ) : Prop :=
  ∀ H, Good H → H.Nonempty → (∑ A ∈ H, b A) ≤ b (region H)

private lemma no_merge (g : Finset V → ℝ) (h : Best g Q S)
    (small : ∀ H, Best g H S → Q.card ≤ H.card) (hs : H ⊆ Q)
    (hne : H.Nonempty) (gain : (∑ B ∈ H, g B) ≤ g (region H)) :
    H.card ≤ 1 := by
  obtain ⟨B,hB⟩ := hne
  have ne : (region H).Nonempty := (h.1.1.live B (hs hB)).mono (inside hB)
  obtain ⟨new,dis⟩ := replace_parts h.1 hs ⟨single_good ne,single_region (region H)⟩
  have ge : (∑ B ∈ Q, g B) ≤ ∑ B ∈ (Q \ H) ∪ {region H}, g B := by
    rw [sum_union dis, sum_singleton, ← sum_sdiff hs (f := g)]
    exact add_le_add_right gain _
  have bound := small _ ⟨new, fun M hm => (h.2 _ hm).trans ge⟩
  rw [card_union_of_disjoint dis, card_singleton] at bound
  have e := card_sdiff_add_card_eq_card hs
  omega

/-- A fewest-block optimum on a larger ground set preserves all the
blocks of the old optimum, allowing mergers. -/
theorem nested_refinement {T : Finset V} (f b : Finset V → ℝ)
    (hf : Intersecting f) (hb : MergeBonus b) (st : S ⊆ T)
    (hp : Best f P S) (hq : Best (fun A => f A + b A) Q T)
    (small : ∀ H, Best (fun A => f A + b A) H T → Q.card ≤ H.card) :
    ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := by
  intro A hA
  let H := Q.filter (fun B => (A ∩ B).Nonempty)
  have hs : H ⊆ Q := filter_subset _ _
  have hit : ∀ B ∈ H, (A ∩ B).Nonempty := fun _ h => (mem_filter.mp h).2
  have cov : A ⊆ region H := by
    intro x hx
    have mem : x ∈ region Q := by
      rw [hq.1.2]
      apply st
      rw [← hp.1.2]
      exact inside hA hx
    obtain ⟨B,hB,hxB⟩ := in_region.mp mem
    exact in_region.mpr ⟨B,mem_filter.mpr ⟨hB,x,mem_inter.mpr ⟨hx,hxB⟩⟩,hxB⟩
  obtain ⟨x,hx⟩ := hp.1.1.live A hA
  obtain ⟨B,hB,_⟩ := in_region.mp (cov hx)
  have hg := subgood hq.1.1 hs
  have first := union_gain f hf A hg hit
  rw [union_eq_right.mpr cov] at first
  have second := split_bound f hp hA hg hit cov
  have third := hb H hg ⟨B,hB⟩
  have size := no_merge _ hq small hs ⟨B,hB⟩ (by rw [sum_add_distrib]; linarith)
  refine ⟨B,hs hB,?_⟩
  intro v hv
  obtain ⟨C,hC,hvC⟩ := in_region.mp (cov hv)
  exact (card_le_one.mp size C hC B hB) ▸ hvC

/-- An optimizer of an intersecting-supermodular block score refines any
fewest-block optimizer after a merge-favouring bonus is added. -/
theorem optimal_refinement (f b : Finset V → ℝ)
    (hf : Intersecting f) (hb : MergeBonus b)
    (hp : Best f P S) (hq : Best (fun A => f A + b A) Q S)
    (small : ∀ H, Best (fun A => f A + b A) H S → Q.card ≤ H.card) :
    ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := by
  exact nested_refinement f b hf hb (Subset.refl _) hp hq small

/-- After inserting one element, an optimum can be found by merging it
with a subfamily of ANY previous optimum and leaving the rest untouched. -/
theorem insert_optimum (f : Finset V → ℝ) (hf : Intersecting f)
    (hp : Best f P S) {v : V} (hv : v ∉ S) :
    ∃ H ⊆ P, Best f (insert (insert v (region H)) (P \ H)) (insert v S) := by
  obtain ⟨Q,hq,small⟩ := exists_best f
    (show parts {insert v S} (insert v S) from
      ⟨single_good (insert_nonempty _ _),single_region _⟩)
  have ext : ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := by
    refine nested_refinement f (fun _ => 0) hf ?_ (subset_insert v S) hp ?_ ?_
    · intro H _ _
      simp
    · simpa using hq
    · simpa using small
  have vn : v ∈ region Q := by rw [hq.1.2]; exact mem_insert_self _ _
  obtain ⟨B,hB,vB⟩ := in_region.mp vn
  let H := P.filter (fun A => A ⊆ B)
  have hs : H ⊆ P := filter_subset _ _
  have avoid : ∀ A ∈ P, v ∉ A := by
    intro A hA h
    exact hv (hp.1.2 ▸ inside hA h)
  have eq : insert v (region H) = B := by
    ext x
    constructor
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact vB
      obtain ⟨C,hC,hx⟩ := in_region.mp hx
      exact (mem_filter.mp hC).2 hx
    intro hx
    have xi : x ∈ insert v S := hq.1.2 ▸ inside hB hx
    rcases mem_insert.mp xi with rfl|xs
    · exact mem_insert_self _ _
    obtain ⟨A,hA,hxA⟩ := in_region.mp (show x ∈ region P by rwa [hp.1.2])
    obtain ⟨C,hC,sub⟩ := ext A hA
    have eq := hq.1.1.unique C hC B hB x (sub hxA) hx
    exact mem_insert_of_mem (in_region.mpr ⟨A,mem_filter.mpr ⟨hA,eq ▸ sub⟩,hxA⟩)
  have rest : region (P \ H) = region (Q.erase B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩ := in_region.mp hx
      obtain ⟨hA,hout⟩ := mem_sdiff.mp hA
      obtain ⟨C,hC,sub⟩ := ext A hA
      have ne : C ≠ B := fun h => hout (mem_filter.mpr ⟨hA,h ▸ sub⟩)
      exact in_region.mpr ⟨C,mem_erase.mpr ⟨ne,hC⟩,sub hxA⟩
    intro hx
    obtain ⟨C,hC,hxC⟩ := in_region.mp hx
    obtain ⟨ne,hC⟩ := mem_erase.mp hC
    have out : x ∉ B := fun h => ne (hq.1.1.unique C hC B hB x hxC h)
    have xi : x ∈ insert v S := hq.1.2 ▸ inside hC hxC
    have xs := (mem_insert.mp xi).resolve_left (fun h => out (h.symm ▸ vB))
    obtain ⟨A,hA,hxA⟩ := in_region.mp (show x ∈ region P by rwa [hp.1.2])
    exact in_region.mpr ⟨A,mem_sdiff.mpr ⟨hA,fun h => out ((mem_filter.mp h).2 hxA)⟩,hxA⟩
  have prior := optimum_sub f hp (show P \ H ⊆ P from sdiff_subset)
  have bound := prior.2 (Q.erase B) ⟨subgood hq.1.1 (erase_subset _ _),rest.symm⟩
  have valid : parts (P \ H) (region (Q.erase B)) := ⟨prior.1.1,rest⟩
  have step := replace_parts hq.1 (erase_subset B Q) valid
  rw [sdiff_erase_self hB] at step
  have ne : B ∉ P \ H := fun h => avoid _ (mem_sdiff.mp h).1 vB
  refine ⟨H,hs,?_⟩
  rw [eq,← singleton_union]
  refine ⟨step.1,fun M hm => (hq.2 M hm).trans ?_⟩
  rw [sum_union step.2,sum_singleton,← add_sum_erase _ _ hB]
  exact add_le_add_right bound _

private def withinBlocks (P : Finset (Finset V)) (B : Finset V) :=
  P.filter (fun A => A ⊆ B)

private lemma members_of_refinement (hp : parts P S) (hq : parts Q S)
    (refines : ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B) (hB : B ∈ Q) :
    region (withinBlocks P B) = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨A,hA,hxA⟩ := in_region.mp hx
    exact (mem_filter.mp hA).2 hxA
  intro hx
  have mem : x ∈ region P := by rw [hp.2, ← hq.2]; exact inside hB hx
  obtain ⟨A,hA,hxA⟩ := in_region.mp mem
  obtain ⟨C,hC,sub⟩ := refines A hA
  have eq := hq.1.unique C hC B hB x (sub hxA) hx
  exact in_region.mpr ⟨A,mem_filter.mpr ⟨hA,eq ▸ sub⟩,hxA⟩

private lemma sum_refinement (f : Finset V → ℝ) (hp : parts P S) (hq : parts Q S)
    (refines : ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B) :
    (∑ B ∈ Q, ∑ A ∈ withinBlocks P B, f A) = ∑ A ∈ P, f A := by
  have cover : Q.biUnion (withinBlocks P) = P := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,_,hA⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hA).1
    intro ha
    obtain ⟨B,hB,sub⟩ := refines A ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ha,sub⟩⟩
  have dis : (Q : Set (Finset V)).PairwiseDisjoint (withinBlocks P) := by
    intro B hB C hC ne
    apply disjoint_left.mpr
    intro A hb hc
    obtain ⟨v,hv⟩ := hp.1.live A (mem_filter.mp hb).1
    exact ne (hq.1.unique B hB C hC v ((mem_filter.mp hb).2 hv) ((mem_filter.mp hc).2 hv))
  rw [← sum_biUnion dis, cover]

/-- Stability under simultaneous bonuses. If no single block bonus ever
beats the original optimum, applying all bonuses cannot beat it either. -/
theorem simultaneous_bonus (f b : Finset V → ℝ)
    (hf : Intersecting f) (hb : MergeBonus b) (hp : Best f P S)
    (one : ∀ Q, parts Q S → ∀ A ∈ Q, (∑ B ∈ Q, f B) + b A ≤ ∑ B ∈ P, f B)
    (H : Finset (Finset V)) (valid : parts H S) :
    (∑ A ∈ H, (f A + b A)) ≤ ∑ A ∈ P, f A := by
  obtain ⟨Q,hq,hmin⟩ := exists_best (fun A => f A + b A) hp.1
  have refines := optimal_refinement f b hf hb hp hq hmin
  apply (hq.2 H valid).trans
  refine le_trans ?_ (sum_refinement f hp.1 hq.1 refines).le
  apply sum_le_sum
  intro B hB
  have eq := members_of_refinement hp.1 hq.1 refines hB
  have sub : withinBlocks P B ⊆ P := filter_subset _ _
  obtain ⟨new,dis⟩ := replace_parts hp.1 sub
    ⟨single_good (hq.1.1.live B hB),(single_region B).trans eq.symm⟩
  have e := one _ new B (mem_union_right _ (mem_singleton_self B))
  rw [sum_union dis, sum_singleton] at e
  have add := sum_sdiff sub (f := f)
  linarith

/-- A nonnegative score that is superadditive on disjoint sets. -/
structure Resource (w : Finset V → ℝ) : Prop where
  nn : ∀ A, 0 ≤ w A
  merge : ∀ A B, Disjoint A B → w A + w B ≤ w (A ∪ B)

private lemma threshold_bonus (w : Finset V → ℝ) (hw : Resource w)
    (p : ℝ) (hp : 0 ≤ p) : MergeBonus (fun A => max 0 (w A - p)) := by
  intro H hg hne
  clear hne
  dsimp only
  induction H using Finset.induction_on with
  | empty => simp
  | @insert A H ha ih =>
    have sub := subset_insert A H
    have d := good_disjoint hg (mem_insert_self A H) sub ha
    have prev := ih (subgood hg sub)
    rw [region_insert, sum_insert ha]
    have h1 := hw.nn A
    have h2 := hw.nn (region H)
    have h3 := hw.merge _ _ d
    refine le_trans (add_le_add le_rfl prev) ?_
    rcases le_total (w A) p with h|h
    · rw [max_eq_left (sub_nonpos.mpr h), zero_add]
      exact max_le_max le_rfl (by linarith)
    rw [max_eq_right (sub_nonneg.mpr h)]
    rcases le_total (w (region H)) p with h'|h'
    · rw [max_eq_left (sub_nonpos.mpr h')]
      exact le_max_of_le_right (by linarith)
    rw [max_eq_right (sub_nonneg.mpr h')]
    exact le_max_of_le_right (by linarith)

lemma merge_resource (w : Finset V → ℝ) (hw : Resource w)
    (hg : Good H) : (∑ A ∈ H, w A) ≤ w (region H) := by
  induction H using Finset.induction_on with
  | empty => rw [sum_empty]; exact hw.nn _
  | @insert A H ha ih =>
    have sub := subset_insert A H
    have d := good_disjoint hg (mem_insert_self A H) sub ha
    rw [region_insert, sum_insert ha]
    exact le_trans (add_le_add le_rfl (ih (subgood hg sub))) (hw.merge _ _ d)

lemma cap_merge (f : Finset V → ℝ) (k : ℝ)
    (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) (h0 : f ∅ ≤ k)
    (hg : Good H) (hne : H.Nonempty) :
    (∑ A ∈ H, f A) ≤ f (region H) + ((H.card:ℝ) - 1) * k := by
  induction H using Finset.induction_on with
  | empty => simp at hne
  | @insert A H ha ih =>
    rcases H.eq_empty_or_nonempty with h|h
    · subst H
      simp [single_region]
    have sub := subset_insert A H
    have d := good_disjoint hg (mem_insert_self A H) sub ha
    have prev := ih (subgood hg sub) h
    have step := hf A (region H)
    rw [disjoint_iff_inter_eq_empty.mp d] at step
    rw [sum_insert ha, region_insert, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith

private lemma bound_at_cap (f : Finset V → ℝ) (w : Finset V → ℝ) (hw : Resource w) (k c : ℝ)
    (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) (h0 : f ∅ ≤ k)
    (single : ∀ M, parts M S → ∀ A ∈ M, (∑ B ∈ M, f B) + w A ≤ c)
    (hq : parts Q S) (hs : H ⊆ Q) (hne : H.Nonempty) :
    (∑ B ∈ Q, f B) + (∑ B ∈ H, w B) ≤ c + ((H.card:ℝ) - 1) * k := by
  obtain ⟨B,hB⟩ := hne
  have ne : (region H).Nonempty := (hq.1.live B (hs hB)).mono (inside hB)
  obtain ⟨new,dis⟩ := replace_parts hq hs ⟨single_good ne,single_region (region H)⟩
  have s := single _ new _ (mem_union_right _ (mem_singleton_self (region H)))
  rw [sum_union dis, sum_singleton] at s
  have ww := merge_resource w hw (subgood hq.1 hs)
  have e := sum_sdiff hs (f := f)
  have cap := cap_merge f k hf h0 (subgood hq.1 hs) ⟨B,hB⟩
  linarith

/-- Feasibility of all mixed tests for a particular parameter p.
The empty marking and arbitrary nonempty markings both matter. -/
def Feasible (f : Finset V → ℝ) (w : Finset V → ℝ) (S : Finset V) (k c p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ k ∧ ∀ Q, parts Q S → ∀ H ⊆ Q,
  (∑ A ∈ Q, f A) + (∑ A ∈ H, w A) ≤ c + ((H.card:ℝ) - 1) * p

/-- The exponentially many markings collapse to one partition score. -/
theorem prescribed_score (f w : Finset V → ℝ) (k c p : ℝ)
    (pn : 0 ≤ p) (pk : p ≤ k)
    (opt : Best (fun A => f A + max 0 (w A - p)) P S) :
    Feasible f w S k c p ↔
      (∑ A ∈ P, (f A + max 0 (w A - p))) ≤ c - p := by
  constructor
  · intro test
    let H := P.filter (fun A => p < w A)
    have bound := test.2.2 P opt.1 H (filter_subset _ _)
    have eq : (∑ A ∈ P, max 0 (w A - p)) = ∑ A ∈ H, (w A - p) := by
      unfold H
      rw [sum_filter]
      apply sum_congr rfl
      intro A _
      split
      · exact max_eq_right (by linarith)
      · exact max_eq_left (by linarith)
    rw [sum_add_distrib,eq,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  intro test
  refine ⟨pn,pk,?_⟩
  intro Q hQ H hs
  have bound : (∑ A ∈ H, (w A - p)) ≤ ∑ A ∈ Q, max 0 (w A - p) := by
    refine le_trans (b := ∑ A ∈ H, max 0 (w A - p)) (sum_le_sum fun i _ => le_max_right _ _) ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => le_max_left _ _)
  have limit := (opt.2 Q hQ).trans test
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at bound
  rw [sum_add_distrib] at limit
  linarith

/-- Adding a clipped monotone supermodular score preserves intersecting
supermodularity. This permits successive insertion for a prescribed count. -/
theorem clipped_score (f w : Finset V → ℝ) (p : ℝ) (hf : Intersecting f)
    (hw : Intersecting w) (mono : Monotone w) :
    Intersecting (fun A => f A + max 0 (w A - p)) := by
  intro A B ne
  dsimp only
  have fa := hf A B ne
  have wa := hw A B ne
  have left : w A ≤ w (A ∪ B) := mono subset_union_left
  have right : w B ≤ w (A ∪ B) := mono subset_union_right
  have u := le_max_right (0:ℝ) (w (A ∪ B) - p)
  have i := le_max_right (0:ℝ) (w (A ∩ B) - p)
  have un := le_max_left (0:ℝ) (w (A ∪ B) - p)
  have inn := le_max_left (0:ℝ) (w (A ∩ B) - p)
  rcases le_total 0 (w A - p) with a|a <;> rcases le_total 0 (w B - p) with b|b
  · rw [max_eq_right a,max_eq_right b]
    linarith
  · rw [max_eq_right a,max_eq_left b]
    linarith
  · rw [max_eq_left a,max_eq_right b]
    linarith
  · rw [max_eq_left a,max_eq_left b]
    linarith

/-- If a maximizing violated inequality is cleared by increasing the
parameter, every remaining violation has a strictly smaller penalty. -/
theorem penalty_drop (a b s t p q : ℝ) (inc : p < q)
    (best : b - t*p ≤ a - s*p) (clear : a - s*q ≤ 0)
    (failed : 0 < b - t*q) : t < s := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr inc.le)]

private lemma bound_at_slack (f : Finset V → ℝ) (w : Finset V → ℝ) (c p : ℝ)
    (hf : Intersecting f) (hw : Resource w)
    (single : ∀ M, parts M S → ∀ A ∈ M, (∑ B ∈ M, f B) + w A ≤ c)
    (hp : Best f P S) (hn : 0 ≤ p) (e : p = c - ∑ B ∈ P, f B)
    (hq : parts Q S) (hs : H ⊆ Q) :
    (∑ A ∈ Q, f A) + (∑ A ∈ H, w A) ≤ c + ((H.card:ℝ) - 1) * p := by
  let b := fun A => max 0 (w A - p)
  have one : ∀ M, parts M S → ∀ A ∈ M, (∑ B ∈ M, f B) + b A ≤ ∑ B ∈ P, f B := by
    intro M hm A ha
    unfold b
    rw [add_max]
    exact max_le (by simpa using hp.2 M hm) (by linarith [single M hm A ha])
  have all := simultaneous_bonus f b hf (threshold_bonus w hw p hn) hp one Q hq
  rw [sum_add_distrib] at all
  have bound : (∑ A ∈ H, (w A - p)) ≤ ∑ A ∈ Q, b A := by
    refine le_trans (b := ∑ A ∈ H, b A) (sum_le_sum fun i _ => le_max_right _ _) ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => le_max_left _ _)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at bound
  linarith

/-- The optimal mixed-test parameter equals the cap or the residual slack,
whichever is smaller. This also covers zero capacity and disconnected examples. -/
theorem largest_parameter (f : Finset V → ℝ) (w : Finset V → ℝ) (S : Finset V)
    (k c : ℝ) (hS : S.Nonempty)
    (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) (h0 : f ∅ ≤ k)
    (hw : Resource w) (hk : 0 ≤ k)
    (single : ∀ M, parts M S → ∀ A ∈ M, (∑ B ∈ M, f B) + w A ≤ c) :
    ∃ P, Best f P S ∧
      let p := min k (c - ∑ B ∈ P, f B)
      Feasible f w S k c p ∧ (∀ t, Feasible f w S k c t → t ≤ p) := by
  obtain ⟨P,hp,_⟩ := exists_best f ⟨single_good hS,single_region S⟩
  let d := c - ∑ B ∈ P, f B
  have hd : 0 ≤ d := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨A,hA,_⟩ := in_region.mp (hp.1.2.symm ▸ hx : x ∈ region P)
    unfold d
    linarith [single P hp.1 A hA, hw.nn A]
  refine ⟨P,hp,⟨le_min hk hd,min_le_left _ _,?_⟩,?_⟩
  · intro Q hQ H hs
    rcases le_total d k with h|h
    · rw [min_eq_right h]
      exact bound_at_slack f w c d (fun A B _ => hf A B) hw single hp hd rfl hQ hs
    rw [min_eq_left h]
    rcases H.eq_empty_or_nonempty with hem|hne
    · subst H
      simp only [sum_empty, add_zero, card_empty, Nat.cast_zero]
      unfold d at h
      linarith [hp.2 Q hQ]
    exact bound_at_cap f w hw k c hf h0 single hQ hs hne
  · intro t h
    apply le_min h.2.1
    have e := h.2.2 P hp.1 ∅ (empty_subset P)
    simp only [sum_empty, add_zero, card_empty, Nat.cast_zero] at e
    linarith

/-- Fable's localized version. Only merges within one fixed optimizer
must be tested. The conclusion still ranges over every partition. -/
theorem local_bonus (f b : Finset V → ℝ)
    (hf : Intersecting f) (hb : MergeBonus b) (hp : Best f P S)
    (one : ∀ H ⊆ P, H.Nonempty → f (region H) + b (region H) ≤ ∑ A ∈ H, f A)
    (Q : Finset (Finset V)) (valid : parts Q S) :
    (∑ A ∈ Q, (f A + b A)) ≤ ∑ A ∈ P, f A := by
  obtain ⟨R,hr,hmin⟩ := exists_best (fun A => f A + b A) hp.1
  have refines := optimal_refinement f b hf hb hp hr hmin
  apply (hr.2 Q valid).trans
  refine le_trans ?_ (sum_refinement f hp.1 hr.1 refines).le
  apply sum_le_sum
  intro B hB
  have eq := members_of_refinement hp.1 hr.1 refines hB
  have sub : withinBlocks P B ⊆ P := filter_subset _ _
  have live : (withinBlocks P B).Nonempty := by
    obtain ⟨x,hx⟩ := hr.1.1.live B hB
    rw [← eq] at hx
    obtain ⟨A,hA,_⟩ := in_region.mp hx
    exact ⟨A,hA⟩
  simpa only [eq] using one _ sub live

/-- Single-block tests can be replaced by a single subset lattice,
even when the slack exceeds the cap. -/
theorem single_iff_merges (f w : Finset V → ℝ) (c : ℝ)
    (hf : Intersecting f) (hw : Resource w) (hp : Best f P S) (hS : S.Nonempty) :
    (∀ Q, parts Q S → ∀ A ∈ Q, (∑ B ∈ Q, f B) + w A ≤ c) ↔
    (∀ H ⊆ P, H.Nonempty →
      (∑ B ∈ P, f B) - (∑ B ∈ H, f B) + f (region H) + w (region H) ≤ c) := by
  constructor
  · intro test H sub live
    obtain ⟨A,hA⟩ := live
    obtain ⟨x,hx⟩ := hp.1.1.live _ (sub hA)
    have ne : (region H).Nonempty := ⟨x, inside hA hx⟩
    obtain ⟨new,dis⟩ := replace_parts hp.1 sub
      ⟨single_good ne,single_region (region H)⟩
    have e := test _ new _ (mem_union_right _ (mem_singleton_self _))
    rw [sum_union dis, sum_singleton] at e
    linarith only [e,sum_sdiff sub (f := f)]
  intro test Q hQ A hA
  let t := c - ∑ B ∈ P, f B
  have ht : 0 ≤ t := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨B,hB,_⟩ := in_region.mp (hp.1.2.symm ▸ hx : x ∈ region P)
    have e := test {B} (singleton_subset_iff.mpr hB) (singleton_nonempty B)
    rw [single_region,sum_singleton] at e
    unfold t
    linarith [hw.nn B]
  let b := fun H => max 0 (w H - t)
  have reduced : ∀ H ⊆ P, H.Nonempty → f (region H) + b (region H) ≤ ∑ A ∈ H, f A := by
    intro H sub live
    obtain ⟨B,hB⟩ := live
    obtain ⟨x,hx⟩ := hp.1.1.live _ (sub hB)
    have ne : (region H).Nonempty := ⟨x, inside hB hx⟩
    have e := (optimum_sub f hp sub).2 {region H} ⟨single_good ne,single_region (region H)⟩
    rw [sum_singleton] at e
    unfold b t
    rw [add_max,add_zero]
    exact max_le e (by linarith only [test H sub ⟨B,hB⟩])
  have all := local_bonus f b hf (threshold_bonus w hw t ht) hp reduced Q hQ
  rw [sum_add_distrib] at all
  have lim : w A - t ≤ ∑ B ∈ Q, b B :=
    (le_max_right _ _).trans (single_le_sum (f:=b) (fun _ _ => le_max_left _ _) hA)
  unfold t at lim
  linarith only [lim,all]

/-- The same optimizer supplies the subset tests and the largest
feasible parameter, including the case in which the cap is active. -/
theorem reduced_parameter (f w : Finset V → ℝ) (k c : ℝ)
    (hS : S.Nonempty) (hp : Best f P S)
    (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    (h0 : f ∅ ≤ k) (hw : Resource w) (hk : 0 ≤ k)
    (test : ∀ H ⊆ P, H.Nonempty →
      (∑ B ∈ P, f B) - (∑ B ∈ H, f B) + f (region H) + w (region H) ≤ c) :
    let p := min k (c - ∑ B ∈ P, f B)
    Feasible f w S k c p ∧ (∀ t, Feasible f w S k c t → t ≤ p) := by
  have single := (single_iff_merges f w c (fun A B _ => hf A B) hw hp hS).mpr test
  obtain ⟨Q,hq,e⟩ := largest_parameter f w S k c hS hf h0 hw hk single
  have eq := le_antisymm (hp.2 Q hq.1) (hq.2 P hp.1)
  rw [← eq]
  exact e

/-- Total weight of resources whose terminal supports lie entirely in A. -/
def internal {E : Type*} (e : Finset E) (support : E → Finset V) (w : E → ℝ)
    (A : Finset V) := ∑ i ∈ e, if support i ⊆ A then w i else 0

variable {E F : Type*}

/-- Internal weight is supermodular for arbitrary finite port sets. -/
theorem internal_supermodular (e : Finset E) (s : E → Finset V) (w : E → ℝ)
    (hw : ∀ i ∈ e, 0 ≤ w i) (A B : Finset V) :
    internal e s w A + internal e s w B ≤ internal e s w (A ∪ B) + internal e s w (A ∩ B) := by
  unfold internal
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases a : s i ⊆ A
  · have u : s i ⊆ A ∪ B := a.trans subset_union_left
    by_cases b : s i ⊆ B
    · simp [a,b,u,subset_inter a b]
    have n : ¬s i ⊆ A ∩ B := fun h => b (h.trans inter_subset_right)
    simp [a,b,u,n]
  by_cases b : s i ⊆ B
  · have u : s i ⊆ A ∪ B := b.trans subset_union_right
    have n : ¬s i ⊆ A ∩ B := fun h => a (h.trans inter_subset_left)
    simp [a,b,u,n]
  rw [if_neg a, if_neg b, add_zero]
  apply add_nonneg <;> split <;> first | exact hw i hi | exact le_rfl

private lemma internal_zero (e : Finset E) (s : E → Finset V) (w : E → ℝ)
    (hs : ∀ i ∈ e, (s i).Nonempty) : internal e s w ∅ = 0 := by
  apply sum_eq_zero
  intro i hi
  have n : ¬s i ⊆ (∅ : Finset V) := by
    obtain ⟨x,hx⟩ := hs i hi
    exact fun sub => notMem_empty x (sub hx)
  exact if_neg n

/-- Apply the interval endpoint theorem to selectable pairs. A helper resource
has the optional vertex in addition to the nonempty terminal support t i. -/
theorem port_parameter (S : Finset V) (hS : S.Nonempty)
    (e : Finset E) (s : E → Finset V) (a : E → ℝ)
    (j : Finset F) (t : F → Finset V) (b : F → ℝ)
    (ha : ∀ i ∈ e, 0 ≤ a i) (hs : ∀ i ∈ e, (s i).Nonempty)
    (hb : ∀ i ∈ j, 0 ≤ b i) (ht : ∀ i ∈ j, (t i).Nonempty)
    (k : ℝ) (hk : 0 ≤ k) :
    let f := fun A => k + internal e s a A
    let w := internal j t b
    let c := k + (∑ i ∈ e, a i) + (∑ i ∈ j, b i)
    (∀ M, parts M S → ∀ A ∈ M, (∑ B ∈ M, f B) + w A ≤ c) →
    ∃ P, Best f P S ∧
      let p := min k (c - ∑ B ∈ P, f B)
      Feasible f w S k c p ∧ (∀ r, Feasible f w S k c r → r ≤ p) := by
  intro f w c single
  apply largest_parameter f w S k c hS _ _ _ hk single
  · intro A B
    unfold f
    linarith [internal_supermodular e s a ha A B]
  · simp [f,internal_zero e s a hs]
  · constructor
    · intro A
      unfold w internal
      apply sum_nonneg
      intro i hi
      split
      · exact hb i hi
      exact le_rfl
    intro A B dis
    have u := internal_supermodular j t b hb A B
    rw [disjoint_iff_inter_eq_empty.mp dis, internal_zero j t b ht, add_zero] at u
    exact u

/-- With nonnegative rewards for containing fixed supports and arbitrary
single-vertex costs there is a largest maximizing set. Every permutation
preserving the objective fixes that same maximizer. -/
theorem symmetric_closure [Fintype V] (e : Finset E) (s : E → Finset V) (w : E → ℝ)
    (hw : ∀ i ∈ e, 0 ≤ w i) (cost : V → ℝ) :
    let gain := fun A => internal e s w A - ∑ x ∈ A, cost x
    ∃ B, (∀ A, gain A ≤ gain B) ∧ (∀ A, gain A = gain B → A ⊆ B) ∧
      ∀ σ : V ≃ V, (∀ A, gain (A.map σ.toEmbedding) = gain A) →
        B.map σ.toEmbedding = B := by
  intro gain
  obtain ⟨S,_,best⟩ := exists_max_image (univ : Finset (Finset V)) gain univ_nonempty
  have maxS : ∀ A, gain A ≤ gain S := fun A => best A (mem_univ _)
  let opts := (univ : Finset (Finset V)).filter (fun A => gain A = gain S)
  have incl (A) : A ∈ opts ↔ gain A = gain S := by simp [opts]
  obtain ⟨B,hB,hmax⟩ := exists_max_image opts card ⟨S,(incl S).mpr rfl⟩
  have eq := (incl B).mp hB
  have largest : ∀ A, gain A = gain B → A ⊆ B := by
    intro A h
    have big : gain (A ∪ B) = gain S := by
      have sub : gain A + gain B ≤ gain (A ∪ B) + gain (A ∩ B) := by
        unfold gain
        have modl : (∑ x ∈ A ∪ B, cost x) + (∑ x ∈ A ∩ B, cost x) =
            (∑ x ∈ A, cost x) + (∑ x ∈ B, cost x) := sum_union_inter
        linarith [internal_supermodular e s w hw A B]
      exact le_antisymm (maxS _) (by linarith [maxS (A ∩ B)])
    have sz := hmax (A ∪ B) ((incl _).mpr big)
    exact union_eq_right.mp (eq_of_subset_of_card_le subset_union_right sz).symm
  refine ⟨B,fun A => (maxS A).trans_eq eq.symm,largest,?_⟩
  intro σ perm
  exact eq_of_subset_of_card_le (largest _ (perm B)) (by simp)

end
end Extensions.Partition
