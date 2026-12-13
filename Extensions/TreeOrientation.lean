import Extensions.RootFlow
import Extensions.TreeCounts

/-! A minimally connected finite selection has a root orientation with one
incoming edge at every nonroot vertex. Loops and parallel candidates are allowed. -/
namespace Extensions.Choice
open Finset
noncomputable section

namespace Graph
variable {A V : Type*} [DecidableEq A] [DecidableEq V]

omit [DecidableEq A] in
private lemma class_endpoints (G : Graph A V) (X : Finset A)
    (B : Finset V) (hB : B ∈ G.classes X) (a : A) (ha : a ∈ X)
    (active : G.active a) : G.left a ∈ B ↔ G.right a ∈ B := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hB
  have ends := G.valid a active
  simp only [G.mem_block, ends.1, ends.2, true_and]
  constructor
  · intro h f hf
    exact (h f hf).trans (hf a ha active)
  · intro h f hf
    exact (h f hf).trans (hf a ha active).symm

private def pointed (G : Graph A V) : Graph (A × V) V where
  nodes := G.nodes
  left p := G.left p.1
  right p := G.right p.1
  active p := G.active p.1
  valid p := G.valid p.1

private def directions (G : Graph A V) (L : Finset A) (root : V) : Finset (A × V) :=
  (L.product G.nodes).filter fun p => p.2 ≠ root ∧ (p.2 = G.left p.1 ∨ p.2 = G.right p.1)

omit [DecidableEq A] in
private lemma mem_directions (G : Graph A V) (L : Finset A) (root : V) (p : A × V) :
    p ∈ directions G L root ↔ p.1 ∈ L ∧ p.2 ∈ G.nodes ∧ p.2 ≠ root ∧
      (p.2 = G.left p.1 ∨ p.2 = G.right p.1) := by
  rcases p with ⟨a,v⟩
  simp only [directions, mem_filter, Finset.product_eq_sprod, mem_product]
  tauto

omit [DecidableEq A] in
private lemma direction_tests (G : Graph A V) (L : Finset A) (root : V)
    (live : root ∈ G.nodes) (connected : G.Connected L) :
    Tests Prod.snd (directions G L root) (G.nodes.erase root) (pointed G).count 1 := by
  classical
  intro F sub
  let H := pointed G
  let X := options Prod.snd (directions G L root) F
  have not_root : root ∉ F := fun h => (mem_erase.mp (sub h)).1 rfl
  have parts := H.classes_parts X
  have outside : ∀ B ∈ H.classes X, ∃ v, v ∈ B ∧ v ∉ F := by
    intro B hB
    by_contra! insideF
    obtain ⟨x, hx⟩ := parts.1.live B hB
    have hxnodes : x ∈ G.nodes := by
      change x ∈ H.nodes
      exact parts.2 ▸ Extensions.Partition.inside hB hx
    have root_out : root ∉ B := fun h => not_root (insideF root h)
    obtain ⟨a, ha, act, cross⟩ := G.connected_cuts.mp connected B x hxnodes root live hx root_out
    have make (v : V) (hv : v ∈ B) (endpoint : v = G.left a ∨ v = G.right a) :
        (a,v) ∈ X := by
      have vf := insideF v hv
      have vn : v ∈ G.nodes := (mem_erase.mp (sub vf)).2
      have vr : v ≠ root := (mem_erase.mp (sub vf)).1
      exact mem_filter.mpr ⟨(mem_directions G L root (a,v)).mpr ⟨ha,vn,vr,endpoint⟩,vf⟩
    by_cases left : G.left a ∈ B
    · have h := H.class_endpoints X B hB (a,G.left a)
        (make _ left (Or.inl rfl)) act
      exact cross h
    · have right : G.right a ∈ B := by
        by_contra no
        exact cross (by simp [left,no])
      have h := H.class_endpoints X B hB (a,G.right a)
        (make _ right (Or.inr rfl)) act
      exact cross h
  let rep : Finset V → V := fun B =>
    if h : ∃ v, v ∈ B ∧ v ∉ F then h.choose else root
  have rep_mem (B : Finset V) (hB : B ∈ H.classes X) : rep B ∈ B ∧ rep B ∉ F := by
    dsimp [rep]
    rw [dif_pos (outside B hB)]
    exact (outside B hB).choose_spec
  have inj : Set.InjOn rep (H.classes X) := by
    intro B hB C hC eq
    exact parts.1.unique B hB C hC (rep B) (rep_mem B hB).1
      (eq.symm ▸ (rep_mem C hC).1)
  have subimage : (H.classes X).image rep ⊆ G.nodes \ F := by
    intro v hv
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hv
    refine mem_sdiff.mpr ⟨?_,(rep_mem B hB).2⟩
    change rep B ∈ H.nodes
    exact parts.2 ▸ Extensions.Partition.inside hB (rep_mem B hB).1
  have bound : H.count X ≤ (G.nodes \ F).card := by
    rw [count,← card_image_of_injOn inj]
    exact card_le_card subimage
  have root_mem : root ∈ G.nodes \ F := mem_sdiff.mpr ⟨live,not_root⟩
  have erase_eq : (G.nodes \ F).erase root = G.nodes.erase root \ F := by
    ext v
    simp only [mem_erase,mem_sdiff]
    tauto
  have card := card_erase_add_one root_mem
  rw [erase_eq] at card
  change H.count X ≤ _
  omega

private lemma rooted_selection (G : Graph A V) (L : Finset A) (root : V)
    (live : root ∈ G.nodes) (connected : G.Connected L)
    (minimal : ∀ a ∈ L, ¬ G.Connected (L.erase a)) :
    ∃ Z : Finset (A × V), Z ⊆ directions G L root ∧
      Set.InjOn Prod.fst (Z : Set (A × V)) ∧
      Set.InjOn Prod.snd (Z : Set (A × V)) ∧
      Z.image Prod.fst = L ∧ Z.image Prod.snd = G.nodes.erase root ∧
      L.card + 1 = G.nodes.card := by
  classical
  let H := pointed G
  obtain ⟨Z,hZ,inj,count⟩ := choose Prod.snd (directions G L root) (G.nodes.erase root)
    H.count 1 H.count_anti H.count_super (direction_tests G L root live connected)
  have conn : H.Connected Z := H.connected_iff.mpr count
  have edge_sub : Z.image Prod.fst ⊆ L := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact ((mem_directions G L root p).mp (hZ hp)).1
  have vertex_sub : Z.image Prod.snd ⊆ G.nodes.erase root := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have info := (mem_directions G L root p).mp (hZ hp)
    exact mem_erase.mpr ⟨info.2.2.1,info.2.1⟩
  have edge_conn : G.Connected (Z.image Prod.fst) := by
    intro x hx y hy f hf
    exact conn x hx y hy f (fun p hp act => hf p.1 (mem_image_of_mem Prod.fst hp) act)
  have edge_eq : Z.image Prod.fst = L := by
    apply le_antisymm edge_sub
    intro a ha
    by_contra miss
    apply minimal a ha
    intro x hx y hy f hf
    exact edge_conn x hx y hy f (fun b hb act => hf b
      (mem_erase.mpr ⟨fun eq => miss (eq ▸ hb),edge_sub hb⟩) act)
  have upper : Z.card ≤ (G.nodes.erase root).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card vertex_sub
  have lower := G.connected_card_lower (Z.image Prod.fst) edge_conn
  have images : (Z.image Prod.fst).card ≤ Z.card := card_image_le
  have erase := card_erase_add_one live
  have size : (Z.image Prod.fst).card = Z.card := by omega
  have finj : Set.InjOn Prod.fst (Z : Set (A × V)) := card_image_iff.mp size
  have vertex_eq : Z.image Prod.snd = G.nodes.erase root := by
    apply eq_of_subset_of_card_le vertex_sub
    rw [card_image_of_injOn inj]
    omega
  refine ⟨Z,hZ,finj,inj,edge_eq,vertex_eq,?_⟩
  rw [← edge_eq]
  omega

/-- A minimally connected finite selection has exactly one fewer edge than nodes. -/
theorem card_of_minimal (G : Graph A V) (L : Finset A) (root : V)
    (live : root ∈ G.nodes) (_valid : ∀ a ∈ L, G.active a)
    (connected : G.Connected L) (minimal : ∀ a ∈ L, ¬ G.Connected (L.erase a)) :
    L.card + 1 = G.nodes.card := by
  obtain ⟨_,_,_,_,_,_,h⟩ := rooted_selection G L root live connected minimal
  exact h

/-- Orient a minimally connected selection away from any prescribed root. -/
theorem rootFlow_of_minimal (G : Graph A V) (L : Finset A) (root : V)
    (live : root ∈ G.nodes) (_valid : ∀ a ∈ L, G.active a)
    (connected : G.Connected L) (minimal : ∀ a ∈ L, ¬ G.Connected (L.erase a)) :
    Nonempty (RootFlow G L (fun _ => 1) 1 root) := by
  classical
  obtain ⟨Z,sub,edge_inj,vertex_inj,edge_eq,vertex_eq,_⟩ :=
    rooted_selection G L root live connected minimal
  let enter : A → V → ℝ := fun a v => if (a,v) ∈ Z then 1 else 0
  have info (a : A) (v : V) (h : (a,v) ∈ Z) :=
    (mem_directions G L root (a,v)).mp (sub h)
  refine ⟨⟨enter,?_,?_,?_,?_⟩⟩
  · intro a ha v hv
    dsimp [enter]
    split_ifs <;> norm_num
  · intro a ha v hv left right
    have miss : (a,v) ∉ Z := by
      intro h
      exact (info a v h).2.2.2.elim left right
    exact if_neg miss
  · intro a ha
    have have_pair : a ∈ Z.image Prod.fst := edge_eq.symm ▸ ha
    obtain ⟨⟨b,v⟩,pair,eq⟩ := mem_image.mp have_pair
    dsimp at eq
    subst b
    have zero (w : V) (_hw : w ∈ G.nodes) (ne : w ≠ v) : enter a w = 0 := by
      apply if_neg
      intro h
      have eq := congrArg Prod.snd (edge_inj h pair rfl)
      exact ne eq
    rw [sum_eq_single_of_mem v (info a v pair).2.1 zero]
    exact if_pos pair
  · intro v hv
    by_cases isroot : v = root
    · subst v
      rw [if_pos rfl]
      apply sum_eq_zero
      intro a ha
      exact if_neg (fun h => (info a root h).2.2.1 rfl)
    · rw [if_neg isroot]
      have have_pair : v ∈ Z.image Prod.snd :=
        vertex_eq.symm ▸ mem_erase.mpr ⟨isroot,hv⟩
      obtain ⟨⟨a,w⟩,pair,eq⟩ := mem_image.mp have_pair
      dsimp at eq
      subst w
      have zero (b : A) (_hb : b ∈ L) (ne : b ≠ a) : enter b v = 0 := by
        apply if_neg
        intro h
        have eq := congrArg Prod.fst (vertex_inj h pair rfl)
        exact ne eq
      rw [sum_eq_single_of_mem a (info a v pair).1 zero]
      exact if_pos pair

end Graph
end
end Extensions.Choice
