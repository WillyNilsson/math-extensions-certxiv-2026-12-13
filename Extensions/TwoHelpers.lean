import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer rounding for the component inequalities with two optional vertices.
p and q count the respective appearances. v counts second-only trees.
The coefficient hypotheses come from the components touched by the second
vertex before and after the first vertex is adjoined. -/
namespace Extensions.TwoHelpers

noncomputable section

/-- K is the terminal component count minus one, t the change on
adjoining the first vertex. The number of old components touched by
the second vertex can grow by at most one, and cannot fall to zero
if it was positive. -/
structure Row where
  K : ℤ
  t : ℤ
  before : ℕ
  after : ℕ
  step : after ≤ before+1
  persists : 0 < before → 0 < after
  budget : ℤ

def Row.a (d : Row) : ℤ := 1 - d.before
def Row.b (d : Row) : ℤ := 1 - d.after
def Row.test (d : Row) (k p q v : ℝ) :=
  d.K*k + d.t*p + d.a*v + d.b*(q-v) ≤ d.budget

variable {I : Type*}

def Point (d : I → Row) (k p q v : ℝ) :=
  0 ≤ p ∧ p ≤ k ∧ 0 ≤ v ∧ v ≤ k-p ∧ v ≤ q ∧ q ≤ v+p ∧
  ∀ i, (d i).test k p q v

def Integral (d : I → Row) (k p q : ℤ) := ∃ v : ℤ, Point d k p q v

private lemma tight (x n : ℤ) (h : (x:ℝ) < (n:ℝ)+1) : x ≤ n := by
  have t : x < n+1 := by exact_mod_cast h
  omega

private lemma roundBound (a b N : ℤ) (q v : ℝ)
    (step : a-1 ≤ b) (alt : (a=1 ∧ (b=1 ∨ b=0)) ∨ (a ≤ 0 ∧ b ≤ 0))
    (h : a*v+b*(q-v) ≤ (N:ℝ)) :
    a*⌈v⌉+b*(⌈q⌉-⌈v⌉) ≤ N := by
  rcases alt with ⟨rfl,rfl|rfl⟩|⟨na,nb⟩
  · simp only [Int.cast_one,one_mul,add_sub_cancel] at h ⊢
    simpa using Int.ceil_le.mpr (show q ≤ (N:ℝ) by linarith)
  · simpa using Int.ceil_le.mpr (show v ≤ (N:ℝ) by simpa using h)
  have vn := Int.le_ceil v
  have qn := Int.le_ceil q
  have bn : (b:ℝ) ≤ 0 := by exact_mod_cast nb
  have an : (a:ℝ) ≤ 0 := by exact_mod_cast na
  by_cases order : a ≤ b
  · have neg : (a:ℝ)-b ≤ 0 := sub_nonpos.mpr (by exact_mod_cast order)
    have ans : (a:ℝ)*⌈v⌉+b*((⌈q⌉:ℝ)-⌈v⌉) ≤ (N:ℝ) := by
      linarith only [h, mul_le_mul_of_nonpos_left qn bn,
        mul_le_mul_of_nonpos_left vn neg]
    exact_mod_cast ans
  have e : b = a-1 := by omega
  subst b
  apply tight
  push_cast at h ⊢
  linarith only [h,mul_le_mul_of_nonpos_left qn (by linarith : (a:ℝ)-1 ≤ 0),
    Int.ceil_lt_add_one v]

private lemma one (d : Row) (k p : ℤ) (q v : ℝ) (h : d.test k p q v) :
    d.test k p ⌈q⌉ ⌈v⌉ := by
  have gear : d.a - 1 ≤ d.b := by
    have := d.step
    unfold Row.a Row.b
    omega
  have alt : (d.a=1 ∧ (d.b=1 ∨ d.b=0)) ∨ (d.a≤0 ∧ d.b≤0) := by
    have := d.step
    have persist := d.persists
    unfold Row.a Row.b
    omega
  unfold Row.test at h ⊢
  have b := roundBound d.a d.b (d.budget - d.K*k - d.t*p) q v gear alt
    (by push_cast; linarith)
  have c : d.K*k+d.t*p+d.a*⌈v⌉+d.b*(⌈q⌉-⌈v⌉) ≤ d.budget := by linarith
  exact_mod_cast c

/-- All rows round at the same time, with no bound on their number. -/
theorem round {d : I → Row} {k p : ℤ} {q v : ℝ} (h : Point d k p q v) :
    Point d k p ⌈q⌉ ⌈v⌉ := by
  obtain ⟨p0,pk,v0,vk,vq,qv,t⟩ := h
  have a : ⌈v⌉ ≤ k-p := Int.ceil_le.mpr (by push_cast; exact vk)
  have b : ⌈q⌉ ≤ ⌈v⌉+p := by
    rw [← Int.ceil_add_intCast]
    exact Int.ceil_le_ceil qv
  exact ⟨p0,pk,by exact_mod_cast Int.ceil_nonneg v0,by exact_mod_cast a,
         by exact_mod_cast Int.ceil_le_ceil vq,by exact_mod_cast b,
         fun i => one _ k p q v (t i)⟩

theorem fixed {d : I → Row} {k p q : ℤ} :
    Integral d k p q ↔ ∃ v : ℝ, Point d k p q v := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    have z := round h
    rw [Int.ceil_intCast] at z
    exact ⟨_,z⟩

theorem projected {d : I → Row} {k p : ℤ} :
    (∃ q, Integral d k p q) ↔ ∃ q v : ℝ, Point d k p q v := by
  constructor
  · rintro ⟨q,v,h⟩
    exact ⟨q,v,h⟩
  · rintro ⟨q,v,h⟩
    exact ⟨_,_,round h⟩


private def blend (t x y : ℝ) : ℝ := (1-t)*x + t*y

private lemma between {d : I → Row} {k p q v k' p' q' v' : ℝ}
    (h : Point d k p q v) (g : Point d k' p' q' v') (t : ℝ)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    Point d (blend t k k') (blend t p p') (blend t q q') (blend t v v') := by
  obtain ⟨a,b,c,e,f,u,r⟩ := h
  obtain ⟨a',b',c',e',f',u',r'⟩ := g
  have one := sub_nonneg.mpr hi
  unfold Point blend
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg one a) (mul_nonneg lo a')
  · exact add_le_add (mul_le_mul_of_nonneg_left b one) (mul_le_mul_of_nonneg_left b' lo)
  · exact add_nonneg (mul_nonneg one c) (mul_nonneg lo c')
  · linarith only [mul_le_mul_of_nonneg_left e one,mul_le_mul_of_nonneg_left e' lo]
  · exact add_le_add (mul_le_mul_of_nonneg_left f one) (mul_le_mul_of_nonneg_left f' lo)
  · linarith only [mul_le_mul_of_nonneg_left u one,mul_le_mul_of_nonneg_left u' lo]
  · intro i
    specialize r i
    specialize r' i
    unfold Row.test at r r' ⊢
    linarith only [mul_le_mul_of_nonneg_left r one,mul_le_mul_of_nonneg_left r' lo]

/-- Every intervening integer count of the first vertex occurs after
rounding the other two variables. -/
theorem interval {d : I → Row} {k p r s : ℤ}
    (h : ∃ q, Integral d k p q) (g : ∃ q, Integral d k r q)
    (lo : p ≤ s) (hi : s ≤ r) : ∃ q, Integral d k s q := by
  by_cases ne : p = r
  · have eq : s=p := by omega
    rwa [eq]
  obtain ⟨q,v,a⟩ := projected.mp h
  obtain ⟨q',v',b⟩ := projected.mp g
  have x : (p:ℝ) ≤ s := by exact_mod_cast lo
  have y : (s:ℝ) ≤ r := by exact_mod_cast hi
  have u : (p:ℝ) < r := by exact_mod_cast (show p<r by omega)
  let t := ((s:ℝ)-p)/(r-p)
  have dn := sub_pos.mpr u
  have tn : 0 ≤ t := div_nonneg (sub_nonneg.mpr x) dn.le
  have tu : t ≤ 1 := (div_le_one dn).mpr (by linarith)
  have w := between a b t tn tu
  have kk : blend t k k = k := by unfold blend; ring
  have pp : blend t p r = s := by
    unfold blend
    have hmul : t*((r:ℝ)-p)=(s:ℝ)-p := div_mul_cancel₀ _ dn.ne'
    linarith only [hmul]
  rw [kk,pp] at w
  exact projected.mpr ⟨_,_,w⟩

end
end Extensions.TwoHelpers
