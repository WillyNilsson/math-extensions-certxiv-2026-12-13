import Extensions.Representatives
import Extensions.Partition

/-! A graph may have parallel edges, loops and inactive labels.
A component is determined by equality in every coloring that is
constant on edges. This definition also works with isolated vertices. -/

namespace Extensions.Choice
open Finset
noncomputable section

structure Graph (A V : Type*) where
  nodes : Finset V
  left : A → V
  right : A → V
  active : A → Prop
  valid : ∀ a, active a → left a ∈ nodes ∧ right a ∈ nodes

variable {A V : Type*} [DecidableEq V]
namespace Graph
variable (G : Graph A V) {X Y : Finset A} {x y z : V}

def Constant (X : Finset A) (f : V → Finset V) : Prop :=
  ∀ a ∈ X, G.active a → f (G.left a) = f (G.right a)

def Linked (X : Finset A) (x y : V) : Prop :=
  ∀ f, G.Constant X f → f x = f y

def block (X : Finset A) (x : V) : Finset V := by
  classical
  exact G.nodes.filter (G.Linked X x)

def classes (X : Finset A) := G.nodes.image (G.block X)
def count (X : Finset A) := (G.classes X).card
def Connected (X : Finset A) : Prop := ∀ x ∈ G.nodes, ∀ y ∈ G.nodes, G.Linked X x y

omit [DecidableEq V] in
lemma mem_block : y ∈ G.block X x ↔ y ∈ G.nodes ∧ G.Linked X x y := by
  classical
  exact mem_filter

omit [DecidableEq V] in
lemma own (hx : x ∈ G.nodes) : x ∈ G.block X x :=
  G.mem_block.mpr ⟨hx,fun _ _ => rfl⟩

omit [DecidableEq V] in
lemma eq_block (h : G.Linked X x y) : G.block X x = G.block X y := by
  ext z
  simp only [mem_block]
  exact and_congr_right fun _ => ⟨fun u f hf => (h f hf).symm.trans (u f hf),
    fun u f hf => (h f hf).trans (u f hf)⟩

omit [DecidableEq V] in
lemma constant_block (X : Finset A) : G.Constant X (G.block X) :=
  fun _ ha active => G.eq_block (fun _ hf => hf _ ha active)

theorem classes_parts (X : Finset A) :
    Partition.parts (G.classes X) G.nodes := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro B hB
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
    exact ⟨v,G.own hv⟩
  · intro B hB C hC v hb hc
    obtain ⟨u,_,rfl⟩ := mem_image.mp hB
    obtain ⟨w,_,rfl⟩ := mem_image.mp hC
    exact (G.eq_block (G.mem_block.mp hb).2).trans (G.eq_block (G.mem_block.mp hc).2).symm
  ext v
  constructor
  · intro hv
    obtain ⟨B,hB,hv⟩ := mem_biUnion.mp hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hB
    exact (G.mem_block.mp hv).1
  intro hv
  exact mem_biUnion.mpr ⟨G.block X v,mem_image.mpr ⟨v,hv,rfl⟩,G.own hv⟩

/-- Component labels maximize the number of colors among colorings
that are constant on the active edges. -/
theorem colors_le {f : V → Finset V} (h : G.Constant X f) :
    (G.nodes.image f).card ≤ G.count X := by
  classical
  let value := fun B : Finset V => if hb : B.Nonempty then f hb.choose else ∅
  refine card_le_card_of_surjOn value ?_
  intro B hB
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
  refine ⟨G.block X v,mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
  have ne : (G.block X v).Nonempty := ⟨v,G.own hv⟩
  unfold value
  rw [dif_pos ne]
  exact ((G.mem_block.mp ne.choose_spec).2 f h).symm

lemma count_anti : Antitone G.count := by
  intro X Y sub
  exact G.colors_le (f:=G.block Y) (fun _ ha => G.constant_block Y _ (sub ha))

theorem connected_iff : G.Connected X ↔ G.count X ≤ 1 := by
  constructor
  · intro h
    apply card_le_one.mpr
    intro B hB C hC
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hB
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hC
    exact G.eq_block (h u hu w hw)
  intro h u hu v hv
  have eq := card_le_one.mp h (G.block X u) (mem_image.mpr ⟨u,hu,rfl⟩)
    (G.block X v) (mem_image.mpr ⟨v,hv,rfl⟩)
  exact (G.mem_block.mp (eq.symm ▸ (G.own (X:=X) hv) : v ∈ G.block X u)).2

/-- Equivalent cut formulation. Every cut separating two vertices
of the slot contains an active crossing pair. -/
theorem connected_cuts : G.Connected X ↔
    ∀ B : Finset V, ∀ x ∈ G.nodes, ∀ y ∈ G.nodes, x ∈ B → y ∉ B →
      ∃ a ∈ X, G.active a ∧ ¬(G.left a ∈ B ↔ G.right a ∈ B) := by
  constructor
  · intro connect B x hx y hy inX outY
    by_contra bad
    let f := fun v => if v ∈ B then ({x} : Finset V) else ∅
    have hc : G.Constant X f := by
      intro a ha act
      have agree : G.left a ∈ B ↔ G.right a ∈ B := by
        by_contra h
        exact bad ⟨a,ha,act,h⟩
      simp only [f,agree]
    have impossible := connect x hx y hy f hc
    simp [f,inX,outY] at impossible
  intro test x hx y hy f hc
  by_contra ne
  let B := G.nodes.filter (fun v => f x = f v)
  have xb : x ∈ B := mem_filter.mpr ⟨hx,rfl⟩
  have yb : y ∉ B := fun h => ne (mem_filter.mp h).2
  obtain ⟨a,ha,act,na⟩ := test B x hx y hy xb yb
  have ok := G.valid a act
  apply na
  simp only [B,mem_filter,ok.1,ok.2,true_and,hc a ha act]

variable [DecidableEq A]

private lemma equal_if (a : A)
    (h : G.active a → G.block X (G.left a) = G.block X (G.right a)) :
    G.count (insert a X) = G.count X := by
  apply le_antisymm (G.count_anti (subset_insert _ _))
  apply G.colors_le (f:=G.block X)
  intro i hi
  rcases mem_insert.mp hi with rfl|old
  · exact h
  exact G.constant_block X _ old

private lemma strict_if (a : A) (ha : G.active a)
    (ne : G.block X (G.left a) ≠ G.block X (G.right a)) :
    G.count (insert a X) < G.count X := by
  by_contra! h
  have same : G.block (insert a X) (G.left a) = G.block (insert a X) (G.right a) :=
    G.constant_block _ _ (mem_insert_self _ _) ha
  have old : G.Constant X (G.block (insert a X)) :=
    fun _ hi => G.constant_block _ _ (mem_insert_of_mem hi)
  have both := G.valid a ha
  let value := fun B : Finset V => if hb : B.Nonempty then G.block (insert a X) hb.choose else ∅
  have ev : ∀ v ∈ G.nodes, value (G.block X v) = G.block (insert a X) v := by
    intro v hv
    have ne' : (G.block X v).Nonempty := ⟨v,G.own hv⟩
    unfold value
    rw [dif_pos ne']
    exact ((G.mem_block.mp ne'.choose_spec).2 _ old).symm
  have im : (G.classes X).image value = G.classes (insert a X) := by
    unfold classes
    rw [image_image]
    exact image_congr (fun v hv => ev v hv)
  have inj := card_image_iff.mp
    (show ((G.classes X).image value).card = (G.classes X).card by
      rw [im]; exact le_antisymm (G.count_anti (subset_insert _ _)) h)
  exact ne (inj (mem_image.mpr ⟨_,both.1,rfl⟩) (mem_image.mpr ⟨_,both.2,rfl⟩)
    ((ev _ both.1).trans (same.trans (ev _ both.2).symm)))

/-- An edge reduces the number of components by at most one. -/
theorem count_insert (X : Finset A) (a : A) :
    G.count X ≤ G.count (insert a X) + 1 := by
  let B := G.block X (G.right a)
  let f := fun v => if G.block X v = B then G.block X (G.left a) else G.block X v
  have hc : G.Constant (insert a X) f := by
    intro i hi act
    rcases mem_insert.mp hi with rfl|old
    · simp [f,B]
    unfold f
    rw [G.constant_block X i old act]
  have sub : G.classes X ⊆ insert B (G.nodes.image f) := by
    intro C hC
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    by_cases h : G.block X v = B
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (mem_image.mpr ⟨v,hv,if_neg h⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (G.colors_le hc) 1))

/-- Marginal gains from adding a single edge decrease as the edge set grows. -/
theorem diminishing (a : A) (sub : X ⊆ Y) :
    G.count (insert a X) + G.count Y ≤ G.count X + G.count (insert a Y) := by
  by_cases h : G.active a → G.block X (G.left a) = G.block X (G.right a)
  · have eq := G.equal_if a h
    have e : G.active a → G.block Y (G.left a) = G.block Y (G.right a) := by
      intro act
      have g : G.Linked X (G.left a) (G.right a) :=
        (G.mem_block.mp ((h act).symm ▸ (G.own (X:=X) (G.valid a act).2) :
          G.right a ∈ G.block X (G.left a))).2
      exact g _ (fun b hb => G.constant_block Y b (sub hb))
    rw [eq,G.equal_if a e]
  push Not at h
  have drop := G.strict_if a h.1 h.2
  have bound := G.count_insert Y a
  omega

private lemma diminish_set (Z : Finset A) (sub : X ⊆ Y) :
    G.count (Z ∪ X) + G.count Y ≤ G.count X + G.count (Z ∪ Y) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a Z _ ih =>
    rw [insert_union, insert_union]
    have step := G.diminishing a (show Z ∪ X ⊆ Z ∪ Y from union_subset_union (Subset.rfl) sub)
    omega

/-- Supermodularity of the number of connected components. -/
theorem count_super (X Y : Finset A) :
    G.count X + G.count Y ≤ G.count (X ∪ Y) + G.count (X ∩ Y) := by
  have z := G.diminish_set X (show X ∩ Y ⊆ Y from inter_subset_right)
  rw [union_eq_left.mpr inter_subset_left,add_comm (G.count (X ∩ Y))] at z
  exact z

end Graph

variable {E J : Type*} [DecidableEq A] [DecidableEq E]

/-- Sum of the numbers of components, including isolated vertices. -/
def total (K : Finset J) (G : J → Graph A V) (X : Finset A) :=
  ∑ j ∈ K, (G j).count X

omit [DecidableEq A] in
private lemma total_anti (K : Finset J) (G : J → Graph A V) :
    Antitone (total K G) :=
  fun _ _ h => sum_le_sum (fun j _ => (G j).count_anti h)

private lemma total_super (K : Finset J) (G : J → Graph A V) (X Y : Finset A) :
    total K G X + total K G Y ≤ total K G (X ∪ Y) + total K G (X ∩ Y) := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun j _ => (G j).count_super _ _)

/-- The prescribed-slot sufficiency statement. In every slot the assigned
pairs connect its vertices. No two chosen pairs consume the same resource. -/
theorem select_connected (K : Finset J) (G : J → Graph A V)
    (live : ∀ j ∈ K, (G j).nodes.Nonempty)
    (o : A → E) (L : Finset A) (S : Finset E)
    (tests : Tests o L S (total K G) K.card) :
    ∃ Z ⊆ L, Set.InjOn o (Z : Set A) ∧ ∀ j ∈ K, (G j).Connected Z := by
  obtain ⟨Z,hZ,inj,le⟩ :=
    choose o L S (total K G) K.card (total_anti K G) (total_super K G) tests
  refine ⟨Z,hZ,inj,fun j hj => (G j).connected_iff.mpr ?_⟩
  classical
  have bound : (∑ _i ∈ K.erase j, 1 : ℕ) ≤ ∑ i ∈ K.erase j, (G i).count Z := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨x,hx⟩ := live i (mem_of_mem_erase hi)
    exact card_pos.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hj] at bound
  unfold total at le
  have a := add_sum_erase K (fun i => (G i).count Z) hj
  omega

variable [DecidableEq J]

private lemma total_insert (K : Finset J) (G : J → Graph A V)
    (color : A → J) (unique : ∀ j ∈ K, ∀ a, (G j).active a → color a = j)
    (X : Finset A) (a : A) :
    total K G X ≤ total K G (insert a X) + 1 := by
  have b : total K G X ≤ ∑ j ∈ K, ((G j).count (insert a X) +
      if color a = j then 1 else 0) := by
    refine sum_le_sum fun j hj => ?_
    split
    · exact (G j).count_insert X a
    next h =>
      have inactive : ¬(G j).active a := fun act => h (unique j hj a act)
      have e : (G j).count (insert a X) = (G j).count X :=
        Graph.equal_if _ a (fun act => (inactive act).elim)
      rw [e,add_zero]
  rw [sum_add_distrib] at b
  refine b.trans (Nat.add_le_add_left ?_ _)
  simp only [sum_ite_eq]
  split <;> omega

private lemma total_more (K : Finset J) (G : J → Graph A V)
    (color : A → J) (unique : ∀ j ∈ K, ∀ a, (G j).active a → color a = j)
    (X H : Finset A) :
    total K G X ≤ total K G (H ∪ X) + H.card := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert a H ha ih =>
    rw [insert_union,card_insert_of_notMem ha]
    have b := total_insert K G color unique (H ∪ X) a
    omega

/-- Exact prescribed-slot test. Each candidate belongs to at most one slot. -/
theorem packing_iff (K : Finset J) (G : J → Graph A V)
    (live : ∀ j ∈ K, (G j).nodes.Nonempty)
    (color : A → J) (unique : ∀ j ∈ K, ∀ a, (G j).active a → color a = j)
    (o : A → E) (L : Finset A) (S : Finset E) (valid : ∀ a ∈ L, o a ∈ S) :
    (∃ Z ⊆ L, Set.InjOn o (Z : Set A) ∧ ∀ j ∈ K, (G j).Connected Z) ↔
      Tests o L S (total K G) K.card := by
  refine ⟨?_,select_connected K G live o L S⟩
  rintro ⟨Z,sub,inj,connect⟩ F _
  let H := Z.filter (fun a => o a ∉ F)
  have size : H.card ≤ (S \ F).card := by
    rw [← card_image_of_injOn (f:=o) (inj.mono (show (H : Set A) ⊆ Z from filter_subset _ _))]
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨h,n⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨valid a (sub h),n⟩
  have incl : Z ⊆ H ∪ options o L F := by
    intro a ha
    by_cases h : o a ∈ F
    · exact mem_union_right _ (mem_filter.mpr ⟨sub ha,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
  have good : total K G Z ≤ K.card := by
    have t : total K G Z ≤ ∑ _j ∈ K, (1:ℕ) :=
      sum_le_sum (fun j hj => (G j).connected_iff.mp (connect j hj))
    simpa using t
  exact (total_more K G color unique (options o L F) H).trans
    (Nat.add_le_add (((total_anti K G) incl).trans good) size)

end
end Extensions.Choice
