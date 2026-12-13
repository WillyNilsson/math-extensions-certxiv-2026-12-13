import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Removing r linear equations from the check labels of a GHZ target
costs at most r copies. The proof works over every field, and for all
finite numbers of independent Z-label slots. -/
namespace Extensions.Shorten
open Module LinearMap Finset
noncomputable section

universe u v w

structure Register (K : Type u) [Field K] where
  space : Type v
  [add : AddCommGroup space]
  [mod : Module K space]
  [finite : FiniteDimensional K space]

attribute [instance] Register.add Register.mod Register.finite

variable {K : Type u} [Field K] {J : Type w} {E D : Register.{u,v} K}

abbrev Check (J : Type w) (E : Register.{u,v} K) :=
  E.space × (J → Dual K E.space)

def pair (j : J) (x y : Check J E) : K := y.2 j x.1 - x.2 j y.1

def dim (E : Register.{u,v} K) : ℕ := finrank K E.space

def extend (J : Type w) (i : D.space →ₗ[K] E.space) (p : E.space →ₗ[K] D.space) :
    Check J D →ₗ[K] Check J E :=
  i.prodMap (LinearMap.pi fun j => p.dualMap.comp
    (LinearMap.proj (φ := fun _ : J => Dual K D.space) j))

private theorem preserves (i : D.space →ₗ[K] E.space) (p : E.space →ₗ[K] D.space)
    (inv : p.comp i = LinearMap.id) (j : J) (x y : Check J D) :
    pair j (extend (D:=D) (E:=E) J i p x) (extend (D:=D) (E:=E) J i p y) =
      pair j x y := by
  have eq (z : D.space) : p (i z) = z := LinearMap.congr_fun inv z
  change y.2 j (p (i x.1)) - x.2 j (p (i y.1)) = _
  rw [eq,eq]
  rfl

private theorem restrictOne (a : Dual K E.space) :
    ∃ (D : Register.{u,v} K) (i : D.space →ₗ[K] E.space)
      (p : E.space →ₗ[K] D.space), p.comp i = LinearMap.id ∧
        (∀ x, a (i x) = 0) ∧ dim E ≤ dim D + 1 := by
  let S := LinearMap.ker a
  let D : Register.{u,v} K := ⟨S⟩
  let i : D.space →ₗ[K] E.space := S.subtype
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  refine ⟨D,i,p,hp,fun x => x.property,?_⟩
  have h := a.finrank_range_add_finrank_ker
  have k := a.range.finrank_le
  rw [finrank_self] at k
  change finrank K E.space ≤ finrank K (ker a) + 1
  omega

variable [Fintype J]

private theorem splitOne (L : Dual K (Check J E)) :
    ∃ (D : Register.{u,v} K) (f : Check J D →ₗ[K] Check J E),
      dim E ≤ dim D + 1 ∧ (∀ x, L (f x) = 0) ∧
      ∀ j x y, pair j (f x) (f y) = pair j x y := by
  classical
  by_cases test : ∀ z : J → Dual K E.space, L (0,z) = 0
  · let a : Dual K E.space := L.comp (LinearMap.inl K _ _)
    obtain ⟨D,i,p,inv,h,dimh⟩ := restrictOne (E:=E) a
    let f := extend (E:=E) (D:=D) J i p
    refine ⟨D,f,dimh,?_,preserves (E:=E) (D:=D) i p inv⟩
    intro x
    have e : f x = (i x.1,0) + (0,(f x).2) := by
      exact Prod.ext (by change i x.1 = i x.1 + 0; simp) (by simp)
    rw [e,map_add,test,add_zero]
    exact h x.1
  obtain ⟨z,hz⟩ := not_forall.mp test
  obtain ⟨j,hj⟩ : ∃ j : J, L (0,Pi.single j (z j)) ≠ 0 := by
    by_contra! h
    have hz' : (0,z) = ∑ j : J, ((0: E.space),Pi.single j (z j)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      simp only [Prod.snd_sum,Finset.univ_sum_single]
    apply hz
    rw [hz',map_sum]
    exact Finset.sum_eq_zero (fun j _ => h j)
  obtain ⟨D,i,p,inv,h,dimh⟩ := restrictOne (E:=E) (z j)
  let a : Check J E := (0,Pi.single j (z j))
  have ha : L a ≠ 0 := hj
  let g := extend (E:=E) (D:=D) J i p
  let c : Dual K (Check J D) := (L a)⁻¹ • L.comp g
  let f := g - c.smulRight a
  refine ⟨D,f,dimh,?_,?_⟩
  · intro x
    change L (g x - c x • a) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    change L (g x) - (L a)⁻¹ * L (g x) * L a = 0
    rw [mul_comm _ (L a),← mul_assoc,mul_inv_cancel₀ ha,one_mul,sub_self]
  intro b x y
  have hz0 (v : D.space) : a.2 b (i v) = 0 := by
    by_cases bj : b=j
    · subst b
      simpa [a] using h v
    simp [a,Pi.single_eq_of_ne bj]
  have first (v : Check J D) : (f v).1 = i v.1 := by
    change i v.1 - c v • (0:E.space) = i v.1
    simp
  have second (v : Check J D) (w : D.space) :
      (f v).2 b (i w) = v.2 b w := by
    change (v.2 b (p (i w)) - c v * a.2 b (i w)) = _
    have ei : p (i w) = w := LinearMap.congr_fun inv w
    rw [ei,hz0,mul_zero,sub_zero]
  unfold pair
  rw [first,first,second,second]

/-- A simultaneous shortening. Each local alternating form is preserved,
including the last party's form obtained by summing these. -/
theorem compress (constraints : List (Dual K (Check J E))) :
    ∃ (D : Register.{u,v} K) (f : Check J D →ₗ[K] Check J E),
      dim E ≤ dim D + constraints.length ∧
      (∀ L ∈ constraints, ∀ x, L (f x) = 0) ∧
      ∀ j x y, pair j (f x) (f y) = pair j x y := by
  suffices ∀ n : ℕ, ∀ E : Register.{u,v} K, ∀ cs : List (Dual K (Check J E)),
      cs.length = n → ∃ (D : Register.{u,v} K) (f : Check J D →ₗ[K] Check J E),
        dim E ≤ dim D + n ∧ (∀ L ∈ cs, ∀ x, L (f x) = 0) ∧
        ∀ j x y, pair j (f x) (f y) = pair j x y from this _ E constraints rfl
  intro n
  induction n with
  | zero =>
    intro E cs he
    exact ⟨E,LinearMap.id,by simp,by simp [List.length_eq_zero_iff.mp he],fun _ _ _ => rfl⟩
  | succ n ih =>
    intro E cs he
    cases cs with
    | nil => simp at he
    | cons L cs =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      obtain ⟨D,f,b,h,t⟩ := splitOne L
      obtain ⟨G,g,b',h',t'⟩ := ih D (cs.map (fun v => v.comp f)) (by simp [he])
      refine ⟨G,f.comp g,by omega,?_,?_⟩
      · intro M hm x
        rcases List.mem_cons.mp hm with eq | inside
        · subst M
          exact h (g x)
        exact h' _ (List.mem_map.mpr ⟨M,inside,rfl⟩) x
      intro j x y
      exact (t j (g x) (g y)).trans (t' j x y)

end
end Extensions.Shorten
