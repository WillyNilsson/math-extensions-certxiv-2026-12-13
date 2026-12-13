import Extensions.Components
import Mathlib.Data.Finset.Prod

/-! Exact partition test for disjoint connected spanning subgraphs.
One index is spent on one pair in one slot. A connected subgraph
can be pruned to a tree without using new resources. -/

namespace Extensions.Choice
open Finset
noncomputable section

/-- Each physical resource has a nonempty terminal support.
The bit says whether the optional vertex is also a port. -/
structure Inventory (E V : Type*) where
  S : Finset E
  T : Finset V
  h : V
  live : T.Nonempty
  free : h ∉ T
  support : E → Finset V
  spoke : E → Bool
  fits : ∀ i ∈ S, support i ⊆ T
  nonempty : ∀ i ∈ S, (support i).Nonempty

namespace Inventory
variable {E V J : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq J]
variable (I : Inventory E V)

abbrev Pick (E J V : Type*) := E × J × V × V

def ports (e : E) := if I.spoke e then insert I.h (I.support e) else I.support e

def vertices (H : Finset J) (j : J) :=
  if j ∈ H then insert I.h I.T else I.T

def view (H : Finset J) (j : J) : Graph (Pick E J V) V where
  nodes := I.vertices H j
  left a := a.2.2.1
  right a := a.2.2.2
  active a := a.2.1 = j ∧ a.2.2.1 ∈ I.vertices H j ∧ a.2.2.2 ∈ I.vertices H j
  valid _ ha := ha.2

def choices (K H : Finset J) : Finset (Pick E J V) :=
  let U := insert I.h I.T
  (I.S ×ˢ K ×ˢ U ×ˢ U).filter fun a =>
    a.2.2.1 ≠ a.2.2.2 ∧ a.2.2.1 ∈ I.ports a.1 ∧ a.2.2.2 ∈ I.ports a.1 ∧
    a.2.2.1 ∈ I.vertices H a.2.1 ∧ a.2.2.2 ∈ I.vertices H a.2.1

def Pack (K H : Finset J) : Prop :=
  ∃ Z ⊆ I.choices K H, Set.InjOn Prod.fst (Z : Set (Pick E J V)) ∧
    ∀ j ∈ K, (I.view H j).Connected Z

/-- All terminal supports of an unmarked resource must fit within
one block. For a resource containing the helper, that block must be marked. -/
def covered (P M : Finset (Finset V)) : Finset E := by
  classical
  exact I.S.filter fun e => ∃ B ∈ (if I.spoke e then M else P), I.support e ⊆ B

def Bound (K H : Finset J) : Prop :=
  ∀ P, Partition.parts P I.T → ∀ M ⊆ P,
    (K \ H).card * P.card + H.card * ((P \ M).card + 1) ≤
      K.card + (I.S \ I.covered P M).card

omit [DecidableEq E] in
private lemma allowed (e : E) {v : V} (hv : v ∈ I.support e) : v ∈ I.ports e := by
  unfold ports
  split
  · exact mem_insert_of_mem hv
  exact hv

omit [DecidableEq E] in
private lemma scope (H : Finset J) (j : J) : I.T ⊆ I.vertices H j := by
  unfold vertices
  split
  · exact subset_insert _ _
  exact Subset.rfl

omit [DecidableEq E] in
private lemma wide (H : Finset J) (j : J) : I.vertices H j ⊆ insert I.h I.T := by
  unfold vertices
  split
  · exact Subset.rfl
  exact subset_insert _ _

omit [DecidableEq E] in
private lemma inside {P M : Finset (Finset V)} {e : E} :
    e ∈ I.covered P M ↔ e ∈ I.S ∧ ∃ B ∈ (if I.spoke e then M else P), I.support e ⊆ B := by
  classical
  exact mem_filter

private lemma tested (K H : Finset J) :
    I.Pack K H ↔ Tests Prod.fst (I.choices K H) I.S (total K (I.view H)) K.card := by
  refine packing_iff K (I.view H) ?_ (fun a => a.2.1) ?_ _ _ _ ?_
  · intro j _
    exact I.live.mono (I.scope H j)
  · intro _ _ _ h
    exact h.1
  intro a ha
  exact (mem_product.mp (mem_filter.mp ha).1).1

private def layer (K H : Finset J) (F : Finset E) :=
  options Prod.fst (I.choices K H) F

private lemma layer_mem {K H : Finset J} {F : Finset E} {e : E} {j : J} {x y : V}
    (hs : F ⊆ I.S) (he : e ∈ F) (hj : j ∈ K) (ne : x ≠ y)
    (hx : x ∈ I.ports e) (hy : y ∈ I.ports e)
    (sx : x ∈ I.vertices H j) (sy : y ∈ I.vertices H j) :
    (e,j,x,y) ∈ I.layer K H F := by
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hs he,mem_product.mpr ⟨hj,
      mem_product.mpr ⟨I.wide H j sx,I.wide H j sy⟩⟩⟩,ne,hx,hy,sx,sy⟩,he⟩

private lemma same_option {K H : Finset J} {F : Finset E} {e : E} {j : J} {x y : V}
    (hs : F ⊆ I.S) (he : e ∈ F) (hj : j ∈ K)
    (hx : x ∈ I.ports e) (hy : y ∈ I.ports e)
    (sx : x ∈ I.vertices H j) (sy : y ∈ I.vertices H j) :
    (I.view H j).block (I.layer K H F) x = (I.view H j).block (I.layer K H F) y := by
  by_cases ne : x = y
  · rw [ne]
  exact (I.view H j).constant_block _ _ (I.layer_mem hs he hj ne hx hy sx sy) ⟨rfl,sx,sy⟩

/-- The cliques on the terminal supports define the partition used
in the sufficiency proof. Including the diagonal has no effect on components. -/
private def core : Graph (E × V × V) V where
  nodes := I.T
  left a := a.2.1
  right a := a.2.2
  active a := a.2.1 ∈ I.T ∧ a.2.2 ∈ I.T
  valid _ ha := ha

private def drawn (F : Finset E) :=
  (F ×ˢ I.T ×ˢ I.T).filter fun a => a.2.1 ∈ I.support a.1 ∧ a.2.2 ∈ I.support a.1

private def terminal (F : Finset E) := I.core.classes (I.drawn F)

private def marked (F : Finset E) := (I.terminal F).filter fun B =>
  ∃ e ∈ F, I.spoke e = true ∧ I.support e ⊆ B

omit [DecidableEq E] in
private lemma contained {F : Finset E} (hs : F ⊆ I.S) :
    F ⊆ I.covered (I.terminal F) (I.marked F) := by
  intro e he
  obtain ⟨x,hx⟩ := I.nonempty e (hs he)
  have tx := I.fits e (hs he) hx
  let B := I.core.block (I.drawn F) x
  have hb : B ∈ I.terminal F := mem_image.mpr ⟨x,tx,rfl⟩
  have fit : I.support e ⊆ B := by
    intro y hy
    have ty := I.fits e (hs he) hy
    apply I.core.mem_block.mpr
    refine ⟨ty,fun f hf => hf (e,x,y) ?_ ⟨tx,ty⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_product.mpr ⟨tx,ty⟩⟩,hx,hy⟩
  apply I.inside.mpr
  refine ⟨hs he,B,?_,fit⟩
  split
  next h => exact mem_filter.mpr ⟨hb,e,he,h,fit⟩
  exact hb

private lemma from_terminal {K H : Finset J} {F : Finset E} {j : J}
    (hs : F ⊆ I.S) (hj : j ∈ K) :
    I.core.Constant (I.drawn F) ((I.view H j).block (I.layer K H F)) := by
  rintro ⟨e,x,y⟩ h a
  obtain ⟨u,hx,hy⟩ := mem_filter.mp h
  have he : e ∈ F := (mem_product.mp u).1
  exact I.same_option hs he hj (I.allowed e hx) (I.allowed e hy)
    (I.scope H j a.1) (I.scope H j a.2)

private lemma upper_avoid {K H : Finset J} {F : Finset E} {j : J}
    (hs : F ⊆ I.S) (hj : j ∈ K) (hn : j ∉ H) :
    (I.view H j).count (I.layer K H F) ≤ (I.terminal F).card := by
  have b := I.core.colors_le (I.from_terminal (H:=H) hs hj)
  have vs : (I.view H j).nodes = I.core.nodes := if_neg hn
  unfold Graph.count Graph.classes
  rw [vs]
  exact b

private lemma upper_use {K H : Finset J} {F : Finset E} {j : J}
    (hs : F ⊆ I.S) (hj : j ∈ K) (use : j ∈ H) :
    (I.view H j).count (I.layer K H F) ≤ (I.terminal F \ I.marked F).card + 1 := by
  classical
  let f := (I.view H j).block (I.layer K H F)
  let label := fun B : Finset V => if hb : B.Nonempty then f hb.choose else ∅
  have hconst : I.core.Constant (I.drawn F) f := I.from_terminal hs hj
  have vs : (I.view H j).nodes = insert I.h I.T := if_pos use
  have sub : (I.view H j).classes (I.layer K H F) ⊆
      insert (f I.h) ((I.terminal F \ I.marked F).image label) := by
    intro W hW
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hW
    rw [vs] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_insert_self _ _
    let B := I.core.block (I.drawn F) x
    have mem : B ∈ I.terminal F := mem_image.mpr ⟨x,hx,rfl⟩
    have eq : ∀ y ∈ B, f y = f x :=
      fun _ hy => ((I.core.mem_block.mp hy).2 f hconst).symm
    by_cases mark : B ∈ I.marked F
    · obtain ⟨e,he,sp,sup⟩ := (mem_filter.mp mark).2
      obtain ⟨y,hy⟩ := I.nonempty e (hs he)
      have hh : I.h ∈ I.ports e := by simp [ports,sp]
      have m : I.h ∈ I.vertices H j := by simp [vertices,use]
      have z := I.same_option hs he hj (I.allowed e hy) hh
        (I.scope H j (I.fits e (hs he) hy)) m
      exact mem_insert.mpr (Or.inl ((eq y (sup hy)).symm.trans z))
    have live : B.Nonempty := ⟨x,I.core.own hx⟩
    refine mem_insert_of_mem (mem_image.mpr ⟨B,mem_sdiff.mpr ⟨mem,mark⟩,?_⟩)
    unfold label
    rw [dif_pos live]
    exact eq _ live.choose_spec
  exact (card_le_card sub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

/-- The entire family of marked tests suffices, with fixed slots
including the optional vertex. -/
theorem pack_of_bound (K H : Finset J) (sub : H ⊆ K) (bound : I.Bound K H) :
    I.Pack K H := by
  apply (I.tested K H).mpr
  intro F hs
  have sm : I.marked F ⊆ I.terminal F := filter_subset _ _
  have ok := bound _ (I.core.classes_parts (I.drawn F)) _ sm
  have le : I.S \ I.covered (I.terminal F) (I.marked F) ⊆ I.S \ F := by
    intro e he
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun h => (mem_sdiff.mp he).2 (I.contained hs h)⟩
  refine le_trans ?_ (ok.trans (Nat.add_le_add_left (card_le_card le) K.card))
  let c := fun j => (I.view H j).count (I.layer K H F)
  change ∑ j ∈ K, c j ≤ _
  rw [← sum_sdiff sub (f:=c)]
  apply Nat.add_le_add
  · have z : (∑ j ∈ K \ H, c j) ≤ ∑ _j ∈ K \ H, (I.terminal F).card :=
      sum_le_sum fun _ m => I.upper_avoid hs (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
    simpa [terminal] using z
  have z : (∑ j ∈ H, c j) ≤ ∑ _j ∈ H, ((I.terminal F \ I.marked F).card + 1) :=
    sum_le_sum fun _ m => I.upper_use hs (sub m) m
  simpa [terminal] using z

private def mergeLabel (P M : Finset (Finset V)) (x : V) :=
  ((P \ M).filter fun B => x ∈ B).biUnion id

private lemma label_in {T : Finset V} {P M : Finset (Finset V)}
    (hp : Partition.parts P T) {B : Finset V} (hb : B ∈ P) {x : V} (hx : x ∈ B) :
    mergeLabel P M x = if B ∈ M then ∅ else B := by
  by_cases mark : B ∈ M
  · rw [if_pos mark]
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨C,hC,_⟩ := mem_biUnion.mp hy
    obtain ⟨hc,z⟩ := mem_filter.mp hC
    have eq := hp.1.unique C (mem_sdiff.mp hc).1 B hb x z hx
    exact (mem_sdiff.mp hc).2 (eq.symm ▸ mark)
  rw [if_neg mark]
  ext y
  constructor
  · intro hy
    obtain ⟨C,hC,cy⟩ := mem_biUnion.mp hy
    obtain ⟨hc,z⟩ := mem_filter.mp hC
    have eq := hp.1.unique C (mem_sdiff.mp hc).1 B hb x z hx
    exact eq ▸ (show y ∈ C from cy)
  exact fun hy => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,mark⟩,hx⟩,hy⟩

omit [DecidableEq E] in
private lemma label_h {P M : Finset (Finset V)} (hp : Partition.parts P I.T) :
    mergeLabel P M I.h = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨B,hB,_⟩ := mem_biUnion.mp hx
  obtain ⟨hb,hh⟩ := mem_filter.mp hB
  apply I.free
  rw [← hp.2]
  exact mem_biUnion.mpr ⟨B,(mem_sdiff.mp hb).1,hh⟩

omit [DecidableEq E] in
private lemma covered_label {P M : Finset (Finset V)} (hp : Partition.parts P I.T)
    (sm : M ⊆ P) {H : Finset J} {j : J} {e : E}
    (inside : e ∈ I.covered P M) {x y : V}
    (hx : x ∈ I.ports e) (hy : y ∈ I.ports e)
    (sx : x ∈ I.vertices H j) (sy : y ∈ I.vertices H j) :
    let N := if j ∈ H then M else ∅
    mergeLabel P N x = mergeLabel P N y := by
  obtain ⟨B,hb,fit⟩ := (I.inside.mp inside).2
  have bp : B ∈ P := by
    split at hb
    · exact sm hb
    exact hb
  let N := if j ∈ H then M else ∅
  have one : ∀ v ∈ I.ports e, v ∈ I.vertices H j →
      mergeLabel P N v = if B ∈ N then ∅ else B := by
    intro v hv sv
    by_cases inT : v ∈ I.support e
    · exact label_in hp bp (fit inT)
    have sp : I.spoke e = true := by
      unfold ports at hv
      split at hv
      next h => exact h
      exact False.elim (inT hv)
    rw [ports,if_pos sp] at hv
    have eq := (mem_insert.mp hv).resolve_right inT
    have use : j ∈ H := by
      by_contra miss
      rw [vertices,if_neg miss,eq] at sv
      exact I.free sv
    rw [if_pos sp] at hb
    have hit : B ∈ N := by simpa [N,use] using hb
    rw [eq,I.label_h hp,if_pos hit]
  exact (one x hx sx).trans (one y hy sy).symm

private lemma labels {K H : Finset J} {P M : Finset (Finset V)}
    (hp : Partition.parts P I.T) (sm : M ⊆ P) (j : J) :
    ((I.view H j).nodes.image (mergeLabel P (if j ∈ H then M else ∅))).card ≤
    (I.view H j).count (I.layer K H (I.covered P M)) := by
  apply Graph.colors_le
  rintro ⟨e,i,x,y⟩ hu act
  obtain ⟨h,he⟩ := mem_filter.mp hu
  obtain ⟨_,_,hx,hy,_⟩ := mem_filter.mp h
  exact I.covered_label hp sm he hx hy act.2.1 act.2.2

omit [DecidableEq E] in
private lemma unmerged {H : Finset J} {P : Finset (Finset V)}
    (hp : Partition.parts P I.T) (N : Finset (Finset V)) (j : J) :
    P \ N ⊆ (I.view H j).nodes.image (mergeLabel P N) := by
  intro B hb
  obtain ⟨m,n⟩ := mem_sdiff.mp hb
  obtain ⟨x,hx⟩ := hp.1.live B m
  have ht : x ∈ I.T := by
    rw [← hp.2]
    exact mem_biUnion.mpr ⟨B,m,hx⟩
  exact mem_image.mpr ⟨x,I.scope H j ht,(label_in hp m hx).trans (if_neg n)⟩

/-- Necessity counts all resources except the ones confined to an
unmarked block or to one marked block together with the helper. -/
theorem bound_of_pack (K H : Finset J) (sub : H ⊆ K) (pack : I.Pack K H) :
    I.Bound K H := by
  intro P hp M sm
  let F := I.covered P M
  have ok := (I.tested K H).mp pack F (filter_subset _ _)
  let c := fun j => (I.view H j).count (I.layer K H F)
  refine le_trans ?_ ok
  change _ ≤ ∑ j ∈ K, c j
  rw [← sum_sdiff sub (f:=c)]
  apply Nat.add_le_add
  · have z : (∑ _j ∈ K \ H, P.card) ≤ ∑ j ∈ K \ H, c j := by
      refine sum_le_sum fun j hj => ?_
      have e := I.labels (K:=K) (H:=H) hp sm j
      rw [if_neg (mem_sdiff.mp hj).2] at e
      have u := I.unmerged (H:=H) hp ∅ j
      rw [sdiff_empty] at u
      exact (card_le_card u).trans e
    simpa using z
  have z : (∑ _j ∈ H, ((P \ M).card + 1)) ≤ ∑ j ∈ H, c j := by
    refine sum_le_sum fun j hj => ?_
    have e := I.labels (K:=K) (H:=H) hp sm j
    rw [if_pos hj] at e
    have hh : I.h ∈ (I.view H j).nodes := by
      change I.h ∈ I.vertices H j
      simp [vertices,hj]
    have incl : insert ∅ (P \ M) ⊆ (I.view H j).nodes.image (mergeLabel P M) :=
      insert_subset (mem_image.mpr ⟨I.h,hh,I.label_h hp⟩) (I.unmerged hp M j)
    have ne : ∅ ∉ P \ M := fun h =>
      (hp.1.live ∅ (mem_sdiff.mp h).1).ne_empty rfl
    have a := (card_le_card incl).trans e
    rw [card_insert_of_notMem ne] at a
    exact a
  simpa using z

/-- Exact choice-of-pairs criterion with one optional vertex and
prescribed use. All markings, including the empty one, are quantified. -/
theorem pack_iff (K H : Finset J) (sub : H ⊆ K) : I.Pack K H ↔ I.Bound K H :=
  ⟨I.bound_of_pack K H sub,I.pack_of_bound K H sub⟩

def plain := I.S.filter fun e => I.spoke e = false
def extra := I.S.filter fun e => I.spoke e = true

/-- Score of a terminal block at demand k. -/
def score (k : ℕ) (B : Finset V) : ℝ :=
  (k:ℝ) + Partition.internal I.plain I.support (fun _ => 1) B

/-- Number of helper resources whose terminal support lies in B. -/
def bonus (B : Finset V) : ℝ :=
  Partition.internal I.extra I.support (fun _ => 1) B

def Ordinary (k : ℕ) : Prop :=
  ∀ P, Partition.parts P I.T → ∀ A ∈ P,
    (∑ B ∈ P, I.score k B) + I.bonus A ≤ (k:ℝ) + I.S.card

private def allIn (U : Finset E) (P : Finset (Finset V)) :=
  P.biUnion fun B => U.filter fun e => I.support e ⊆ B

private lemma allIn_count {U : Finset E} {P : Finset (Finset V)} (us : U ⊆ I.S)
    (good : Partition.Good P) :
    ((I.allIn U P).card : ℝ) =
    ∑ B ∈ P, Partition.internal U I.support (fun _ => 1) B := by
  have dis : (P : Set (Finset V)).PairwiseDisjoint
      (fun B => U.filter fun e => I.support e ⊆ B) := by
    intro B hb C hc ne
    apply disjoint_left.mpr
    intro e h1 h2
    obtain ⟨u,b⟩ := mem_filter.mp h1
    obtain ⟨x,hx⟩ := I.nonempty e (us u)
    exact ne (good.unique B hb C hc x (b hx) ((mem_filter.mp h2).2 hx))
  unfold allIn
  rw [card_biUnion dis, Nat.cast_sum]
  apply sum_congr rfl
  intro B _
  unfold Partition.internal
  rw [← sum_filter]
  simp

private lemma covered_count {P M : Finset (Finset V)}
    (hp : Partition.parts P I.T) (sm : M ⊆ P) :
    ((I.covered P M).card:ℝ) =
    (∑ B ∈ P, Partition.internal I.plain I.support (fun _ => 1) B) +
      (∑ B ∈ M, I.bonus B) := by
  have eq : I.covered P M = I.allIn I.plain P ∪ I.allIn I.extra M := by
    ext e
    rw [I.inside, mem_union,allIn,allIn,mem_biUnion,mem_biUnion]
    cases h : I.spoke e <;> simp [plain,extra,h] <;> grind
  have d : Disjoint (I.allIn I.plain P) (I.allIn I.extra M) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨_,_,u⟩ := mem_biUnion.mp he
    obtain ⟨_,_,v⟩ := mem_biUnion.mp hf
    have l := (mem_filter.mp (mem_filter.mp u).1).2
    have r := (mem_filter.mp (mem_filter.mp v).1).2
    simp_all
  have gm : Partition.Good M := ⟨fun _ h => hp.1.live _ (sm h),
    fun _ h _ g => hp.1.unique _ (sm h) _ (sm g)⟩
  rw [eq,card_union_of_disjoint d,Nat.cast_add,I.allIn_count (U:=I.plain) (filter_subset _ _) hp.1,
      I.allIn_count (U:=I.extra) (filter_subset _ _) gm]
  rfl

private lemma score_sum (k : ℕ) (P : Finset (Finset V)) (hp : Partition.parts P I.T) :
    (∑ B ∈ P, I.score k B) = (P.card:ℝ)*k + (I.covered P ∅).card := by
  rw [I.covered_count hp (empty_subset _),sum_empty,add_zero]
  unfold score
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]

/-- The marked tests count each resource only once, including identical
port sets under distinct indices. The real-valued version is exact. -/
theorem bound_iff (K H : Finset J) (sub : H ⊆ K) :
    I.Bound K H ↔ Partition.Feasible (I.score K.card) I.bonus I.T
      K.card (K.card + (I.S.card:ℝ)) H.card := by
  have eq : ∀ P, Partition.parts P I.T → ∀ M ⊆ P,
      ((K \ H).card * P.card + H.card * ((P \ M).card + 1) ≤
         K.card + (I.S \ I.covered P M).card) ↔
      (∑ B ∈ P, I.score K.card B) + (∑ B ∈ M, I.bonus B) ≤
       (K.card:ℝ) + I.S.card + ((M.card:ℝ) - 1) * H.card := by
    intro P hp M sm
    have su : I.covered P M ⊆ I.S := filter_subset _ _
    have cast : ∀ a b : ℕ, a ≤ b ↔ (a:ℝ) ≤ b := by intro a b; norm_cast
    rw [cast,card_sdiff_of_subset sub,card_sdiff_of_subset sm,card_sdiff_of_subset su]
    push_cast [Nat.cast_sub (card_le_card sub),Nat.cast_sub (card_le_card sm),
      Nat.cast_sub (card_le_card su)]
    unfold score
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,I.covered_count hp sm]
    constructor <;> intro t <;> linarith only [t]
  constructor
  · intro test
    refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (card_le_card sub),?_⟩
    exact fun P hp M sm => (eq P hp M sm).mp (test P hp M sm)
  exact fun h P hp M sm => (eq P hp M sm).mpr (h.2.2 P hp M sm)

omit [DecidableEq V] in
private lemma splitCard : I.plain.card + I.extra.card = I.S.card := by
  have eq : I.plain ∪ I.extra = I.S := by
    ext e
    cases t : I.spoke e <;> simp [plain,extra,t]
  have d : Disjoint I.plain I.extra := by
    apply disjoint_left.mpr
    intro e ha hb
    have a := (mem_filter.mp ha).2
    have b := (mem_filter.mp hb).2
    rw [a] at b
    contradiction
  rw [← card_union_of_disjoint d,eq]

def maxUse (k : ℕ) (P : Finset (Finset V)) :=
  min k (k + I.S.card - (P.card*k + (I.covered P ∅).card))

/-- The nonnegative slack is automatically integral for unit capacities. -/
theorem largest_pack (K : Finset J) (ordinary : I.Ordinary K.card) :
    ∃ P, Partition.Best (I.score K.card) P I.T ∧
      (∃ H ⊆ K, I.Pack K H ∧ H.card = I.maxUse K.card P) ∧
      (∀ B ⊆ K, I.Pack K B → B.card ≤ I.maxUse K.card P) := by
  have source := Partition.port_parameter I.T I.live
    I.plain I.support (fun _ => 1) I.extra I.support (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ h => I.nonempty _ (mem_filter.mp h).1)
    (fun _ _ => zero_le_one) (fun _ h => I.nonempty _ (mem_filter.mp h).1)
    (K.card:ℝ) (Nat.cast_nonneg _)
  have size : (K.card:ℝ) + (∑ _e ∈ I.plain, (1:ℝ)) + (∑ _e ∈ I.extra, (1:ℝ)) =
      (K.card:ℝ) + I.S.card := by
    simp only [sum_const,nsmul_eq_mul,mul_one,add_assoc, ← Nat.cast_add,I.splitCard]
  rw [size] at source
  obtain ⟨P,hp,good,upper⟩ := source ordinary
  let c : ℝ := K.card + (I.S.card:ℝ)
  let t : ℝ := c - ∑ B ∈ P, I.score K.card B
  have g : Partition.Feasible (I.score K.card) I.bonus I.T K.card c (min K.card t) := good
  have pos : 0 ≤ t := (le_min_iff.mp g.1).2
  have eq : (I.maxUse K.card P : ℝ) = min (K.card:ℝ) t := by
    unfold maxUse
    unfold t c at pos ⊢
    rw [I.score_sum _ _ hp.1] at pos ⊢
    have a : P.card*K.card + (I.covered P ∅).card ≤ K.card + I.S.card := by
      exact_mod_cast sub_nonneg.mp pos
    rw [Nat.cast_min,Nat.cast_sub a]
    push_cast
    rfl
  have small : I.maxUse K.card P ≤ K.card := min_le_left _ _
  obtain ⟨H,hs,hc⟩ := exists_subset_card_eq small
  refine ⟨P,hp,⟨H,hs,?_,hc⟩,?_⟩
  · apply (I.pack_iff K H hs).mpr
    apply (I.bound_iff K H hs).mpr
    rw [hc,eq]
    exact g
  intro B sub p
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [eq]
  exact upper _ ((I.bound_iff K B sub).mp ((I.pack_iff K B sub).mp p))

/-- Existence of a disjoint connected packing with arbitrary helper use
is equivalent to the ordinary one-block partition tests. -/
theorem ordinary_iff (K : Finset J) :
    I.Ordinary K.card ↔ ∃ H ⊆ K, I.Pack K H := by
  constructor
  · intro test
    obtain ⟨_,_,⟨H,sub,p,_⟩,_⟩ := I.largest_pack K test
    exact ⟨H,sub,p⟩
  rintro ⟨H,sub,p⟩ P hp A hA
  have good := (I.bound_iff K H sub).mp ((I.pack_iff K H sub).mp p)
  have t := good.2.2 P hp {A} (singleton_subset_iff.mpr hA)
  simpa using t

/-- There is a connected packing in exactly r helper slots. -/
def Realized (K : Finset J) (r : ℕ) : Prop :=
  ∃ H ⊆ K, I.Pack K H ∧ H.card = r

theorem realized_iff (K : Finset J) (r : ℕ) :
    I.Realized K r ↔ Partition.Feasible (I.score K.card) I.bonus I.T
      K.card (K.card + (I.S.card:ℝ)) r := by
  constructor
  · rintro ⟨H,sub,p,rfl⟩
    exact (I.bound_iff K H sub).mp ((I.pack_iff K H sub).mp p)
  intro h
  have sm : r ≤ K.card := by exact_mod_cast h.2.1
  obtain ⟨H,sub,eq⟩ := exists_subset_card_eq sm
  refine ⟨H,sub,(I.pack_iff K H sub).mpr ((I.bound_iff K H sub).mpr ?_),eq⟩
  rw [eq]
  exact h

/-- All helper counts between two realized counts are realized. -/
theorem between (K : Finset J) {a b n : ℕ} (x : I.Realized K a) (y : I.Realized K b)
    (an : a ≤ n) (nb : n ≤ b) : I.Realized K n := by
  rw [I.realized_iff] at x y ⊢
  have u : (a:ℝ) ≤ n := by exact_mod_cast an
  have v : (n:ℝ) ≤ b := by exact_mod_cast nb
  refine ⟨Nat.cast_nonneg _,v.trans y.2.1,?_⟩
  intro P hp M sm
  rcases le_total (0:ℝ) (M.card - (1:ℝ)) with h|h
  · exact (x.2.2 P hp M sm).trans (add_le_add_right (mul_le_mul_of_nonneg_left u h) _)
  exact (y.2.2 P hp M sm).trans (add_le_add_right (mul_le_mul_of_nonpos_left v h) _)

/-- Complete integer interval. The upper endpoint uses the same fixed
partition that maximizes the terminal score. -/
theorem packing_interval (K : Finset J) (ordinary : I.Ordinary K.card) :
    ∃ P, Partition.Best (I.score K.card) P I.T ∧
      ∃ L ≤ I.maxUse K.card P, ∀ n : ℕ,
        I.Realized K n ↔ L ≤ n ∧ n ≤ I.maxUse K.card P := by
  classical
  obtain ⟨P,hp,atU,top⟩ := I.largest_pack K ordinary
  let W := K.powerset.filter (fun B => I.Pack K B)
  have ne : W.Nonempty := by
    obtain ⟨H,sub,h,_⟩ := atU
    exact ⟨H,mem_filter.mpr ⟨mem_powerset.mpr sub,h⟩⟩
  obtain ⟨B,hB,small⟩ := exists_min_image W card ne
  obtain ⟨s,w⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp s
  refine ⟨P,hp,B.card,top _ sub w,fun n => ⟨?_,?_⟩⟩
  · rintro ⟨D,sD,pD,rfl⟩
    exact ⟨small D (mem_filter.mpr ⟨mem_powerset.mpr sD,pD⟩),top D sD pD⟩
  rintro ⟨a,b⟩
  exact I.between K ⟨B,sub,w,rfl⟩ atU a b

/-- Once an upper endpoint is attained, all lower-endpoint restrictions
come from markings of size at least two. This avoids ceiling functions. -/
theorem below_max (K : Finset J) (U n : ℕ) (u : I.Realized K U) (le : n ≤ U) :
    I.Realized K n ↔
      ∀ P, Partition.parts P I.T → ∀ M ⊆ P, 2 ≤ M.card →
        (∑ A ∈ P, I.score K.card A) + (∑ A ∈ M, I.bonus A) ≤
          K.card + (I.S.card:ℝ) + ((M.card:ℝ) - 1) * n := by
  rw [I.realized_iff] at u ⊢
  refine ⟨fun h P hp M sm _ => h.2.2 P hp M sm,?_⟩
  have cmp : (n:ℝ) ≤ U := by exact_mod_cast le
  intro low
  refine ⟨Nat.cast_nonneg _,cmp.trans u.2.1,?_⟩
  intro P hp M sm
  by_cases many : 2 ≤ M.card
  · exact low P hp M sm many
  have hn : (M.card:ℝ)-1 ≤ 0 := sub_nonpos.mpr
    (by exact_mod_cast (show M.card ≤ 1 by omega))
  exact (u.2.2 P hp M sm).trans
    (add_le_add_right (mul_le_mul_of_nonpos_left cmp hn) _)

/-- A spanning tree is an inclusion-minimal connected family of pairs.
Each selected pair is indispensable in its own slot. -/
def Trees (K H : Finset J) : Prop :=
  ∃ Z ⊆ I.choices K H, Set.InjOn Prod.fst (Z : Set (Pick E J V)) ∧
    (∀ j ∈ K, (I.view H j).Connected Z) ∧
    ∀ a ∈ Z, ¬(I.view H a.2.1).Connected (Z.erase a)

/-- Pruning preserves the prescribed vertex sets, including helper leaves. -/
theorem prune (K H : Finset J) : I.Pack K H ↔ I.Trees K H := by
  classical
  constructor
  · rintro ⟨Z,sub,inj,con⟩
    let W := Z.powerset.filter fun R => ∀ j ∈ K, (I.view H j).Connected R
    obtain ⟨R,hR,least⟩ := exists_min_image W card
      ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),con⟩⟩
    obtain ⟨b,good⟩ := mem_filter.mp hR
    have sz := mem_powerset.mp b
    refine ⟨R,sz.trans sub,inj.mono sz,good,?_⟩
    intro a ha rem
    apply (card_erase_lt_of_mem ha).not_ge
    refine least (R.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sz),?_⟩)
    intro j hj
    by_cases same : a.2.1 = j
    · rw [← same]
      exact rem
    intro x hx y hy f hc
    apply good j hj x hx y hy f
    intro i hi act
    have ne : i ≠ a := fun e => same (e ▸ (show i.2.1 = j from act.1))
    exact hc i (mem_erase.mpr ⟨ne,hi⟩) act
  rintro ⟨Z,sub,inj,con,_⟩
  exact ⟨Z,sub,inj,con⟩

/-- The ordinary tests exactly characterize existence of a tree packing. -/
theorem tree_packing (K : Finset J) :
    I.Ordinary K.card ↔ ∃ H ⊆ K, I.Trees K H := by
  rw [I.ordinary_iff]
  simp only [I.prune]

/-- A complete real-score test for every prescribed integer helper count. -/
theorem tree_count (K : Finset J) (n : ℕ) :
    (∃ H ⊆ K, I.Trees K H ∧ H.card = n) ↔
      Partition.Feasible (I.score K.card) I.bonus I.T
        K.card (K.card + (I.S.card:ℝ)) n := by
  rw [← I.realized_iff]
  simp only [Realized,I.prune]

/-- The tree counts form an interval with explicit maximal endpoint. -/
theorem tree_interval (K : Finset J) (ordinary : I.Ordinary K.card) :
    ∃ P, Partition.Best (I.score K.card) P I.T ∧
      ∃ L ≤ I.maxUse K.card P, ∀ n : ℕ,
        (∃ H ⊆ K, I.Trees K H ∧ H.card = n) ↔ L ≤ n ∧ n ≤ I.maxUse K.card P := by
  simpa only [Realized,I.prune] using I.packing_interval K ordinary

omit [DecidableEq E] in
/-- Instantiation of the one-optimizer reduction on the actual inventory.
A subset of the maximizing partition is merged in one test. -/
theorem ordinary_iff_merges (k : ℕ) {P : Finset (Finset V)}
    (hp : Partition.Best (I.score k) P I.T) :
    I.Ordinary k ↔ ∀ H ⊆ P, H.Nonempty →
      (∑ A ∈ P, I.score k A) - (∑ A ∈ H, I.score k A) +
        I.score k (Partition.region H) + I.bonus (Partition.region H) ≤
          (k:ℝ) + I.S.card := by
  refine Partition.single_iff_merges _ _ _ ?_ ?_ hp I.live
  · intro A B _
    unfold score
    linarith only [Partition.internal_supermodular I.plain I.support
      (fun _ => 1) (fun _ _ => zero_le_one) A B]
  constructor
  · intro A
    unfold bonus Partition.internal
    apply sum_nonneg
    intro i _
    split <;> norm_num
  intro A B d
  have sm := Partition.internal_supermodular I.extra I.support (fun _ => 1)
    (fun _ _ => zero_le_one) A B
  have e : Partition.internal I.extra I.support (fun _ => 1) ∅ = 0 := by
    unfold Partition.internal
    apply sum_eq_zero
    intro i hi
    have ne := I.nonempty i (mem_filter.mp hi).1
    rw [if_neg (show ¬ I.support i ⊆ ∅ from fun sub => ne.ne_empty (subset_empty.mp sub))]
  rw [disjoint_iff_inter_eq_empty.mp d,e,add_zero] at sm
  exact sm

/-- A common set of linear inequalities describes both demand and use. -/
theorem joint_criterion (K : Finset J) (n : ℕ) :
    (∃ H ⊆ K, I.Trees K H ∧ H.card = n) ↔
      n ≤ K.card ∧ ∀ P, Partition.parts P I.T → ∀ M ⊆ P,
        P.card*K.card + n + (I.covered P M).card ≤
          K.card + I.S.card + M.card*n := by
  rw [I.tree_count]
  have eq : ∀ P, Partition.parts P I.T → ∀ M ⊆ P,
    ((∑ A ∈ P, I.score K.card A) + (∑ A ∈ M, I.bonus A) ≤
       K.card + (I.S.card:ℝ) + ((M.card:ℝ) - 1) * n) ↔
    P.card*K.card + n + (I.covered P M).card ≤ K.card + I.S.card + M.card*n := by
    intro P hp M sm
    have cast : ∀ a b : ℕ, (a:ℝ) ≤ b ↔ a ≤ b := by intro a b; norm_cast
    rw [← cast]
    push_cast
    unfold score
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,I.covered_count hp sm]
    constructor <;> intro t <;> linarith only [t]
  constructor
  · intro h
    exact ⟨by exact_mod_cast h.2.1,fun P hp M sm => (eq P hp M sm).mp (h.2.2 P hp M sm)⟩
  rintro ⟨h,hh⟩
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast h,fun P hp M sm => (eq P hp M sm).mpr (hh P hp M sm)⟩

/-- Every lattice point on a segment between realizable pairs is realizable. -/
theorem no_holes (K L M : Finset J) (r s t a b : ℕ)
    (u : ∃ H ⊆ K, I.Trees K H ∧ H.card = r)
    (v : ∃ H ⊆ L, I.Trees L H ∧ H.card = s)
    (pos : 0 < a+b) (size : (a+b)*M.card = a*K.card+b*L.card)
    (use : (a+b)*t = a*r+b*s) :
    ∃ H ⊆ M, I.Trees M H ∧ H.card = t := by
  rw [I.joint_criterion] at u v ⊢
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [size,use]
    exact Nat.add_le_add (Nat.mul_le_mul_left a u.1) (Nat.mul_le_mul_left b v.1)
  intro P hp H sub
  have y := Nat.mul_le_mul_left a (u.2 P hp H sub)
  have z := Nat.mul_le_mul_left b (v.2 P hp H sub)
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_add]
  rw [mul_left_comm _ P.card M.card, mul_left_comm _ H.card t, size, use]
  exact (by nlinarith only [y,z])

end Inventory
end
end Extensions.Choice
