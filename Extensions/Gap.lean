import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integral change of coordinates for a three-terminal matching.
It applies without enumerating any extreme rays. Every input edge and
the demand are reconstructed. The algebra works also over the integers.
Suggested by GPT-6.3 Astra, checked and implemented by Codex. -/

namespace Extensions.Gap

/-- k is demand. eᵢ and tᵢ are the two triangles' edges opposite i.
mᵢ joins corresponding vertices and aᵢⱼ joins terminal i to helper j. -/
structure Stock (R : Type*) where
  k : R
  e0 : R
  e1 : R
  e2 : R
  m0 : R
  m1 : R
  m2 : R
  t0 : R
  t1 : R
  t2 : R
  a01 : R
  a02 : R
  a10 : R
  a12 : R
  a20 : R
  a21 : R

/-- d is the deficit. s and z give the three degree and six partition
slacks. The matched and direct terminal edges are retained. -/
structure Parts (R : Type*) where
  d : R
  s0 : R
  s1 : R
  s2 : R
  m0 : R
  m1 : R
  m2 : R
  z01 : R
  z02 : R
  z10 : R
  z12 : R
  z20 : R
  z21 : R
  e0 : R
  e1 : R
  e2 : R

section
variable {R : Type*} [CommRing R]

def Stock.price (x : Stock R) : R :=
  2 * (x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2) +
    (x.t0 + x.t1 + x.t2) +
    (x.a01 + x.a02 + x.a10 + x.a12 + x.a20 + x.a21)

/-- The row zᵢⱼ puts both helpers other than i at terminal i and the
remaining helper at terminal j. -/
def split (x : Stock R) : Parts R where
  d := 4 * x.k - x.price
  s0 := x.e1 + x.e2 + x.m0 + x.a01 + x.a02 - x.k
  s1 := x.e0 + x.e2 + x.a10 + x.m1 + x.a12 - x.k
  s2 := x.e0 + x.e1 + x.a20 + x.a21 + x.m2 - x.k
  m0 := x.m0
  m1 := x.m1
  m2 := x.m2
  z01 := x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2 +
    x.a20 + x.a12 + x.a21 + x.t1 + x.t2 - 2 * x.k
  z02 := x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2 +
    x.a10 + x.a21 + x.a12 + x.t2 + x.t1 - 2 * x.k
  z10 := x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2 +
    x.a21 + x.a02 + x.a20 + x.t0 + x.t2 - 2 * x.k
  z12 := x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2 +
    x.a01 + x.a20 + x.a02 + x.t2 + x.t0 - 2 * x.k
  z20 := x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2 +
    x.a12 + x.a01 + x.a10 + x.t0 + x.t1 - 2 * x.k
  z21 := x.e0 + x.e1 + x.e2 + x.m0 + x.m1 + x.m2 +
    x.a02 + x.a10 + x.a01 + x.t1 + x.t0 - 2 * x.k
  e0 := x.e0
  e1 := x.e1
  e2 := x.e2

def Parts.path0 (p : Parts R) : R := p.s1 + p.s2 - p.e0
def Parts.path1 (p : Parts R) : R := p.s0 + p.s2 - p.e1
def Parts.path2 (p : Parts R) : R := p.s0 + p.s1 - p.e2
def Parts.into0 (p : Parts R) : R := p.z10 + p.z20
def Parts.into1 (p : Parts R) : R := p.z01 + p.z21
def Parts.into2 (p : Parts R) : R := p.z02 + p.z12

/-- Four bits per exceptional copy, one per residual tree.
Each aᵢⱼ is used by two gadget units, a star, paths and specified z-trees. -/
def join (p : Parts R) : Stock R where
  k := 4 * p.d + p.s0 + p.s1 + p.s2 + p.m0 + p.m1 + p.m2 +
    p.z01 + p.z02 + p.z10 + p.z12 + p.z20 + p.z21
  e0 := p.e0
  e1 := p.e1
  e2 := p.e2
  m0 := p.m0
  m1 := p.m1
  m2 := p.m2
  t0 := p.d + p.into0
  t1 := p.d + p.into1
  t2 := p.d + p.into2
  a01 := 2 * p.d + p.into2 + p.z20 + p.path1 + p.m1
  a02 := 2 * p.d + p.into1 + p.z10 + p.path2 + p.m2
  a10 := 2 * p.d + p.into2 + p.z21 + p.path0 + p.m0
  a12 := 2 * p.d + p.into0 + p.z01 + p.path2 + p.m2
  a20 := 2 * p.d + p.into1 + p.z12 + p.path0 + p.m0
  a21 := 2 * p.d + p.into0 + p.z02 + p.path1 + p.m1

set_option maxHeartbeats 3000000 in
/-- All sixteen reconstruction identities simultaneously. -/
theorem reconstruction (x : Stock R) : join (split x) = x := by
  cases x
  simp only [split, join, Parts.into0, Parts.into1, Parts.into2, Parts.path0,
    Parts.path1, Parts.path2, Stock.price, Stock.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl | ring

set_option maxHeartbeats 3000000 in
theorem uniqueness (p : Parts R) : split (join p) = p := by
  cases p
  simp only [join, split, Parts.into0, Parts.into1, Parts.into2, Parts.path0,
    Parts.path1, Parts.path2, Stock.price, Parts.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl | ring

end

noncomputable section

/-- Only three terminal degree bounds, six oriented three-part cuts,
the three cuts grouping all helpers and the m,e signs are needed. -/
def Parts.Admissible (p : Parts ℝ) : Prop :=
  0 ≤ p.s0 ∧ 0 ≤ p.s1 ∧ 0 ≤ p.s2 ∧
  0 ≤ p.m0 ∧ 0 ≤ p.m1 ∧ 0 ≤ p.m2 ∧
  0 ≤ p.z01 ∧ 0 ≤ p.z02 ∧ 0 ≤ p.z10 ∧
  0 ≤ p.z12 ∧ 0 ≤ p.z20 ∧ 0 ≤ p.z21 ∧
  0 ≤ p.e0 ∧ 0 ≤ p.e1 ∧ 0 ≤ p.e2 ∧
  0 ≤ p.path0 ∧ 0 ≤ p.path1 ∧ 0 ≤ p.path2

def gadget (d : ℝ) : Stock ℝ :=
  ⟨4*d, 0,0,0, 0,0,0, d,d,d, 2*d,2*d,2*d,2*d,2*d,2*d⟩

private theorem scale_le (p : Parts ℝ) (hp : p.Admissible) : 4*p.d ≤ (join p).k := by
  rcases hp with ⟨hs0, hs1, hs2, hm0, hm1, hm2, hz01, hz02, hz10, hz12, hz20, hz21, he0, he1, he2, -, -, -⟩
  simp only [join]
  linarith

/-- Ratio bound 16/15 in linear form for one fixed matching. -/
theorem ratio (x : Stock ℝ) (hx : (split x).Admissible) :
    15 * x.k ≤ 4 * x.price := by
  have aux := scale_le (split x) hx
  rw [reconstruction] at aux
  change 4*(4*x.k - x.price) ≤ x.k at aux
  linarith

set_option maxHeartbeats 1500000 in
private theorem saturated (p : Parts ℝ) (hp : p.Admissible)
    (eq : (join p).k = 4 * p.d) : join p = gadget p.d := by
  rcases hp with ⟨hs0, hs1, hs2, hm0, hm1, hm2, hz01, hz02, hz10, hz12, hz20, hz21, he0, he1, he2, hpath0, hpath1, hpath2⟩
  simp only [join] at eq
  unfold Parts.path0 at hpath0
  unfold Parts.path1 at hpath1
  unfold Parts.path2 at hpath2
  have van : p.s0 = 0 ∧ p.s1 = 0 ∧ p.s2 = 0 ∧
      p.m0 = 0 ∧ p.m1 = 0 ∧ p.m2 = 0 ∧
      p.z01 = 0 ∧ p.z02 = 0 ∧ p.z10 = 0 ∧
      p.z12 = 0 ∧ p.z20 = 0 ∧ p.z21 = 0 ∧
      p.e0 = 0 ∧ p.e1 = 0 ∧ p.e2 = 0 := by
    repeat' apply And.intro
    all_goals linarith
  rcases van with ⟨vs0, vs1, vs2, vm0, vm1, vm2, vz01, vz02, vz10, vz12, vz20, vz21, ve0, ve1, ve2⟩
  simp [join, gadget, Parts.into0, Parts.into1, Parts.into2,
    Parts.path0, Parts.path1, Parts.path2,
    vs0, vs1, vs2, vm0, vm1, vm2, vz01, vz02, vz10, vz12, vz20, vz21, ve0, ve1, ve2]

/-- Every inventory achieving equality has exactly the displayed form. -/
theorem rigid (x : Stock ℝ) (hx : (split x).Admissible)
    (tight : 15*x.k = 4*x.price) : x = gadget (4*x.k - x.price) := by
  have eq : (join (split x)).k = 4 * (split x).d := by
    rw [reconstruction]
    change x.k = 4*(4*x.k-x.price)
    linarith
  have r := saturated (split x) hx eq
  rw [reconstruction] at r
  exact r

/-- For whole copies, allocate the direct links to two lists of requests.
All remaining requests can use their specified path. -/
theorem direct_edges (s t e : ℕ) (fits : e ≤ s+t) :
    ∃ a b : ℕ, a ≤ s ∧ b ≤ t ∧ a+b=e ∧ (s-a)+(t-b)=s+t-e := by
  exact ⟨min e s, e - min e s, by omega, by omega, by omega, by omega⟩

end
end Extensions.Gap
