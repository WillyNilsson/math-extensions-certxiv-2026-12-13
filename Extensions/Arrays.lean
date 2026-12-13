import Extensions.Alphabets
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Extensions.Arrays
open Finset
noncomputable section

/-- A seed of two q-ary digits is mapped to n symbols. Each pair of
coordinates is a bijection from the seed space to the alphabet squared. -/
def Tight (n q : ℕ) : Prop :=
  ∃ f : Fin q × Fin q → Fin n → Fin q,
    ∀ i j, i ≠ j → Function.Bijective (fun x => (f x i, f x j))

private def evaluate {F : Type*} [Field F] (s : Option F) (x y : F) : F :=
  match s with
  | none => y
  | some t => x + t*y

private lemma recover {F : Type*} [Field F] {s t : Option F} (ne : s ≠ t)
    {x y u v : F} (hs : evaluate s x y = evaluate s u v)
    (ht : evaluate t x y = evaluate t u v) : x = u ∧ y = v := by
  cases s with
  | none =>
    cases t with
    | none => exact False.elim (ne rfl)
    | some b =>
      change y = v at hs
      subst v
      exact ⟨add_right_cancel ht, rfl⟩
  | some a =>
    cases t with
    | none =>
      change y = v at ht
      subst v
      exact ⟨add_right_cancel hs, rfl⟩
    | some b =>
      have ab : a - b ≠ 0 := sub_ne_zero.mpr fun h => ne (congrArg some h)
      change x+a*y = u+a*v at hs
      change x+b*y = u+b*v at ht
      have prod : (a-b)*(y-v) = 0 := by
        calc
          _ = (x+a*y)-(u+a*v)-((x+b*y)-(u+b*v)) := by ring
          _ = 0 := by rw [hs,ht]; ring
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left ab)
      subst v
      exact ⟨add_right_cancel hs, rfl⟩

/-- Two field elements generate q+1 pairwise independent uniform
symbols. Any subset of columns is allowed. -/
theorem of_field (F : Type*) [Field F] [Fintype F] (n q : ℕ)
    (size : Fintype.card F = q) (hn : n ≤ q+1) : Tight n q := by
  classical
  let e : Fin q ≃ F := Fintype.equivOfCardEq (by simp [size])
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Option F) by simpa [size] using hn)
  let f := fun (x : Fin q × Fin q) (i : Fin n) => e.symm (evaluate (c i) (e x.1) (e x.2))
  refine ⟨f, fun i j ne => (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩⟩
  intro u v huv
  have a : f u i = f v i := (Prod.mk.inj huv).1
  have b : f u j = f v j := (Prod.mk.inj huv).2
  obtain ⟨h1,h2⟩ := recover (show c i ≠ c j from fun he => ne (c.injective he))
    (e.symm.injective a) (e.symm.injective b)
  exact Prod.ext (e.injective h1) (e.injective h2)

theorem of_prime_power {q n : ℕ} (hq : IsPrimePow q) (hn : n ≤ q+1) : Tight n q := by
  obtain ⟨p,d,hp,hd,eq⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite _
  apply of_field (GaloisField p d) n q _ hn
  rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd.ne',eq]

/-- Sharp universal upper factor for an index-one array of strength two.
The analytic input is supplied separately. -/
theorem exists_generator (hs : Alphabets.Schoenfeld) (n : ℕ) (hn : 3 ≤ n) :
    ∃ q, IsPrimePow q ∧ n-1 ≤ q ∧ 6*q ≤ 7*(n-1) ∧ Tight n q := by
  obtain ⟨q,hq,lo,hi⟩ := Alphabets.alphabet_bound hs (n-1) (by omega)
  exact ⟨q,hq,lo,hi,of_prime_power hq (by omega)⟩

/-- The counting lower bound uses no field structure. Fixing a row, the
other rows matching it at different coordinates form disjoint sets of size q-1. -/
theorem column_bound (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) (ht : Tight n q) : n ≤ q+1 := by
  classical
  obtain ⟨f,h⟩ := ht
  let z : Fin q × Fin q := (⟨0,by omega⟩,⟨0,by omega⟩)
  let a := fun i => (univ.erase z).filter (fun x => f x i = f z i)
  have size : ∀ i, (a i).card = q-1 := by
    intro i
    have third : ∃ j : Fin n, j ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [h0] at this⟩
      exact ⟨⟨0,by omega⟩,by intro h; exact h0 (congrArg Fin.val h.symm)⟩
    obtain ⟨j,ne⟩ := third
    have bij := h i j ne.symm
    have img : (a i).image (fun x => f x j) = univ.erase (f z j) := by
      ext t
      constructor
      · intro hm
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
        obtain ⟨h0,h1⟩ := mem_filter.mp hx
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro he
        exact (mem_erase.mp h0).1 (bij.1 (Prod.ext h1 he))
      intro hm
      obtain ⟨x,hx⟩ := bij.2 (f z i,t)
      obtain ⟨h1,h2⟩ := Prod.mk.inj hx
      have nz : x ≠ z := by
        intro he
        apply (mem_erase.mp hm).1
        exact h2.symm.trans (congrArg (fun y => f y j) he)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,h1⟩,h2⟩
    have inj : Set.InjOn (fun x => f x j) (↑(a i)) := by
      intro x hx y hy he
      exact bij.1 (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
    rw [← card_image_iff.mpr inj,img,card_erase_of_mem (mem_univ _)]
    simp
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint a := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x h1 h2
    have e : x = z := (h i j ne).1 (Prod.ext (mem_filter.mp h1).2 (mem_filter.mp h2).2)
    exact (mem_erase.mp (mem_filter.mp h1).1).1 e
  have sub : univ.biUnion a ⊆ univ.erase z := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  have bound := card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem (mem_univ _)] at bound
  simp only [size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Fintype.card_prod] at bound
  have pos : 0 < q-1 := by omega
  have eq : q*q-1 = (q+1)*(q-1) := by
    have h1 : q-1+1 = q := by omega
    have h2 := congrArg (fun i => (q+1)*i) h1
    change (q+1)*(q-1+1) = (q+1)*q at h2
    rw [mul_add,mul_one,show (q+1)*q = q*q+q from by ring] at h2
    omega
  rw [eq] at bound
  exact Nat.le_of_mul_le_mul_right bound pos

end
end Extensions.Arrays
