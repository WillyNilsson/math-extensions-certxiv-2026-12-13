import Extensions.Components

/-! Root-specific orientations of a common finite edge allocation.
The constraints are explicit flows to the two endpoints, not assumed cut bounds. -/

namespace Extensions.Choice
open Finset
noncomputable section

variable {A V : Type*} [DecidableEq A] [DecidableEq V]

/-- A root-specific split of each undirected allocation between its endpoints. -/
structure RootFlow (G : Graph A V) (L : Finset A) (weight : A → ℝ)
    (mass : ℝ) (root : V) where
  enter : A → V → ℝ
  nonnegative : ∀ a ∈ L, ∀ v ∈ G.nodes, 0 ≤ enter a v
  supported : ∀ a ∈ L, ∀ v ∈ G.nodes,
    v ≠ G.left a → v ≠ G.right a → enter a v = 0
  split : ∀ a ∈ L, (∑ v ∈ G.nodes, enter a v) = weight a
  incoming : ∀ v ∈ G.nodes,
    (∑ a ∈ L, enter a v) = if v=root then 0 else mass

/-- All roots orient the same nonnegative undirected allocations. -/
structure RootedAllocation (G : Graph A V) (L : Finset A)
    (weight : A → ℝ) (mass : ℝ) : Prop where
  valid : ∀ a ∈ L, G.active a
  nonnegative : ∀ a ∈ L, 0 ≤ weight a
  mass_nonnegative : 0 ≤ mass
  total : (∑ a ∈ L, weight a) = mass*((G.nodes.card:ℝ)-1)
  roots : ∀ root ∈ G.nodes, Nonempty (RootFlow G L weight mass root)

namespace Graph

/-- Candidate pairs internal to a given finite vertex set. -/
def internalPairs (G : Graph A V) (L : Finset A) (B : Finset V) :=
  L.filter fun a => G.left a ∈ B ∧ G.right a ∈ B

end Graph

variable {G : Graph A V} {L F : Finset A} {weight : A → ℝ} {mass : ℝ}

omit [DecidableEq A] in
/-- Rooting in a nonempty vertex set bounds all allocation internal to it. -/
theorem RootedAllocation.internal_bound (h : RootedAllocation G L weight mass)
    (B : Finset V) (live : B.Nonempty) (sub : B ⊆ G.nodes) :
    (∑ a ∈ G.internalPairs L B, weight a) ≤ mass*((B.card:ℝ)-1) := by
  classical
  obtain ⟨root,hr⟩ := live
  obtain ⟨flow⟩ := h.roots root (sub hr)
  have reduce (a) (ha : a ∈ G.internalPairs L B) :
      weight a = ∑ v ∈ B, flow.enter a v := by
    obtain ⟨ha,hx,hy⟩ := mem_filter.mp ha
    rw [← flow.split a ha]
    symm
    apply sum_subset sub
    intro v hv miss
    exact flow.supported a ha v hv
      (fun eq => miss (eq.symm ▸ hx)) (fun eq => miss (eq.symm ▸ hy))
  calc
    (∑ a ∈ G.internalPairs L B, weight a) =
        ∑ a ∈ G.internalPairs L B, ∑ v ∈ B, flow.enter a v :=
      sum_congr rfl reduce
    _ = ∑ v ∈ B, ∑ a ∈ G.internalPairs L B, flow.enter a v := sum_comm
    _ ≤ ∑ v ∈ B, ∑ a ∈ L, flow.enter a v := by
      apply sum_le_sum
      intro v hv
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun a ha _ => flow.nonnegative a ha v (sub hv))
    _ = ∑ v ∈ B, if v=root then 0 else mass :=
      sum_congr rfl (fun v hv => flow.incoming v (sub hv))
    _ = mass*((B.card:ℝ)-1) := by
      have eq (v : V) : (if v=root then 0 else mass) =
          mass-(if v=root then mass else 0) := by
        split_ifs <;> ring
      simp_rw [eq]
      simp [sum_sub_distrib,hr,mul_sub]
      ring

/-- A finite partition accounts exactly for the number of vertices. -/
private lemma partition_card (P : Finset (Finset V)) (S : Finset V)
    (hp : Extensions.Partition.parts P S) :
    (∑ B ∈ P, (B.card:ℝ)) = S.card := by
  have dis : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro B hB C hC ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (hp.1.unique B hB C hC x hx hy)
  have eq : (P.biUnion id).card = ∑ B ∈ P, B.card := card_biUnion dis
  have region : P.biUnion id = S := hp.2
  rw [region] at eq
  exact_mod_cast eq.symm

/-- Root orientations force the concrete component deficit for every subset
of candidate edges. No component inequalities are assumed by the caller. -/
theorem RootedAllocation.component_deficit (h : RootedAllocation G L weight mass)
    (sub : F ⊆ L) :
    mass*((G.count F:ℝ)-1) ≤ ∑ a ∈ L \ F, weight a := by
  classical
  let P := G.classes F
  have hp : Extensions.Partition.parts P G.nodes := G.classes_parts F
  have cover : F ⊆ P.biUnion (G.internalPairs L) := by
    intro a ha
    have act := h.valid a (sub ha)
    have ends := G.valid a act
    let B := G.block F (G.left a)
    have hb : B ∈ P := mem_image.mpr ⟨_,ends.1,rfl⟩
    have left : G.left a ∈ B := G.own ends.1
    have right : G.right a ∈ B := G.mem_block.mpr
      ⟨ends.2,fun f hf => hf a ha act⟩
    exact mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨sub ha,left,right⟩⟩
  have dis : (P : Set (Finset V)).PairwiseDisjoint (G.internalPairs L) := by
    intro B hB C hC ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne (hp.1.unique B hB C hC (G.left a)
      (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1)
  have bound : (∑ a ∈ F, weight a) ≤ mass*((G.nodes.card:ℝ)-P.card) := by
    calc
      (∑ a ∈ F, weight a) ≤ ∑ a ∈ P.biUnion (G.internalPairs L), weight a := by
        apply sum_le_sum_of_subset_of_nonneg cover
        intro a ha _
        obtain ⟨B,_,ha⟩ := mem_biUnion.mp ha
        exact h.nonnegative a (mem_filter.mp ha).1
      _ = ∑ B ∈ P, ∑ a ∈ G.internalPairs L B, weight a := sum_biUnion dis
      _ ≤ ∑ B ∈ P, mass*((B.card:ℝ)-1) := by
        apply sum_le_sum
        intro B hb
        exact h.internal_bound B (hp.1.live B hb) (hp.2 ▸ Extensions.Partition.inside hb)
      _ = mass*((G.nodes.card:ℝ)-P.card) := by
        rw [← mul_sum,sum_sub_distrib,partition_card P G.nodes hp]
        simp
  have split := sum_sdiff sub (f:=weight)
  have total := h.total
  change mass*((P.card:ℝ)-1) ≤ _
  linarith

end
end Extensions.Choice
