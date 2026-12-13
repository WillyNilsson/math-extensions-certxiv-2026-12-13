import Extensions.Arrays

/-! Classical deficiency-one completion of an index-one array.
The argument uses no algebraic structure on the alphabet. -/

namespace Extensions.Arrays
open Finset
noncomputable section
variable {q : ℕ}

abbrev Seed (q : ℕ) := Fin q × Fin q

/-- Two distinct seeds that have no entry in common must share the
new column. Equality is included to make this a reflexive relation. -/
def Together (f : Seed q → Fin q → Fin q) (x y : Seed q) : Prop :=
  x = y ∨ ∀ j, f x j ≠ f y j

private lemma sym {f : Seed q → Fin q → Fin q} {x y : Seed q}
    (h : Together f x y) : Together f y x := by
  rcases h with e|e
  · exact Or.inl e.symm
  exact Or.inr fun j => (e j).symm

variable (f : Seed q → Fin q → Fin q)
    (pair : ∀ i j, i ≠ j → Function.Bijective (fun x => (f x i, f x j)))
include pair

private lemma fiber_size (hq : 2 ≤ q) (i a : Fin q) :
    (univ.filter fun y => f y i = a).card = q := by
  have third : ∃ j : Fin q, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [h0] at this⟩
    exact ⟨⟨0,by omega⟩,by intro h; exact h0 (congrArg Fin.val h.symm)⟩
  obtain ⟨j,ne⟩ := third
  let F := univ.filter (fun y => f y i = a)
  have eq : F.image (fun y => f y j) = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨z,e⟩ := (pair i j ne.symm).2 (a,b)
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,(Prod.mk.inj e).1⟩,(Prod.mk.inj e).2⟩
  have inj : Set.InjOn (fun y => f y j) (↑F) :=
    fun _ hu _ hv e => (pair i j ne.symm).1
      (Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e)
  change F.card = q
  rw [← card_image_iff.mpr inj,eq]
  simp

/-- Every old fiber contains exactly one seed related to x. -/
theorem unique_partner (hq : 2 ≤ q) (x : Seed q) (i a : Fin q) :
    ∃! y, f y i = a ∧ Together f x y := by
  classical
  by_cases on : f x i = a
  · refine ⟨x,⟨on,Or.inl rfl⟩,?_⟩
    rintro y ⟨hy,e|e⟩
    · exact e.symm
    exact (e i (on.trans hy.symm)).elim
  let H := univ.erase i
  let F := univ.filter fun y => f y i = a
  have wit : ∀ j, ∃ z, f z i = a ∧ (j ≠ i → f z j = f x j) := by
    intro j
    by_cases ne : i = j
    · obtain ⟨z,hz⟩ := card_pos.mp
        (show 0 < F.card from (fiber_size f pair hq i a).symm ▸ (by omega : 0 < q))
      exact ⟨z,(mem_filter.mp hz).2,fun e => (e ne.symm).elim⟩
    obtain ⟨z,e⟩ := (pair i j ne).2 (a,f x j)
    exact ⟨z,(Prod.mk.inj e).1,fun _ => (Prod.mk.inj e).2⟩
  choose z hz hit using wit
  have sub : H.image z ⊆ F := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,hz _⟩
  have inj : Set.InjOn z (↑H) := by
    intro j hj l hl eq
    by_contra ne
    have e : z j = x := (pair j l ne).1
      (Prod.ext (hit j (mem_erase.mp hj).1)
        ((congrArg (fun y => f y l) eq).trans (hit l (mem_erase.mp hl).1)))
    exact on ((congrArg (fun y => f y i) e.symm).trans (hz _))
  have one : (F \ H.image z).card = 1 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr inj]
    have sf : F.card = q := fiber_size f pair hq i a
    have sh : H.card = q-1 := by simp [H]
    omega
  obtain ⟨u,eu⟩ := card_eq_one.mp one
  have mem : ∀ y, y ∈ F \ H.image z ↔ f y i = a ∧ Together f x y := by
    intro y
    rw [mem_sdiff]
    constructor
    · rintro ⟨hf,hn⟩
      have hy := (mem_filter.mp hf).2
      refine ⟨hy, Or.inr fun j agree => ?_⟩
      by_cases ji : j = i
      · exact on (by rw [ji] at agree; exact agree.trans hy)
      have e : z j = y := (pair i j (Ne.symm ji)).1
        (Prod.ext ((hz _).trans hy.symm) ((hit j ji).trans agree))
      exact hn (mem_image.mpr ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,e⟩)
    rintro ⟨hy,hy'⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,?_⟩
    intro bad
    obtain ⟨j,hj,rfl⟩ := mem_image.mp bad
    rcases hy' with e|e
    · exact on ((congrArg (fun u => f u i) e).trans hy)
    exact e j (hit j (mem_erase.mp hj).1).symm
  refine ⟨u, (mem u).mp (by rw [eu]; simp),fun y h => ?_⟩
  have b := (mem y).mpr h
  rwa [eu,mem_singleton] at b

theorem together_trans (hq : 2 ≤ q) {x y z : Seed q}
    (a : Together f x y) (b : Together f y z) : Together f x z := by
  by_cases eq : x = z
  · exact Or.inl eq
  refine Or.inr fun i e => ?_
  have one := unique_partner f pair hq y i (f x i)
  exact eq (one.unique ⟨rfl,sym a⟩ ⟨e.symm,b⟩)

/-- Complete q columns by labeling the unique partners on a fixed fiber. -/
theorem append_column (hq : 2 ≤ q) :
    ∃ g : Seed q → Fin q, ∀ i, Function.Bijective (fun x => (f x i,g x)) := by
  classical
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  let representative := fun x => (unique_partner f pair hq x i i).choose
  have valid : ∀ x, f (representative x) i = i ∧ Together f x (representative x) :=
    fun x => (unique_partner f pair hq x i i).choose_spec.1
  refine ⟨fun x => f (representative x) j, fun k =>
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩⟩
  intro u v eq
  have same : representative u = representative v := (pair i j ne).1
    (Prod.ext ((valid u).1.trans (valid v).1.symm) (Prod.mk.inj eq).2)
  have link := (valid u).2
  rw [same] at link
  exact (together_trans f pair hq link (sym (valid v).2)).resolve_right
    (fun no => no k (Prod.mk.inj eq).1)

omit pair in
/-- Classical completion for deficiency one, including nonlinear arrays. -/
theorem completion (hq : 2 ≤ q) (h : Tight q q) : Tight (q+1) q := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨g,hg⟩ := append_column a ha hq
  let e : Fin (q+1) ≃ Option (Fin q) := Fintype.equivOfCardEq (by simp)
  let ext := fun (x : Seed q) (j : Option (Fin q)) => Option.elim j (g x) (a x)
  have ok : ∀ i j, i ≠ j → Function.Bijective (fun x => (ext x i,ext x j)) := by
    rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
      intro x y he
      exact (hg j).1 (Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)
    · exact hg i
    exact ha i j (fun eq => ne (congrArg some eq))
  exact ⟨fun x i => ext x (e i),fun i j ne => ok _ _ (fun h => ne (e.injective h))⟩

end
end Extensions.Arrays
