import Extensions.Design
import Extensions.Completion
import Extensions.Elementary

/-! From a tight order-q array to a forbidden incidence structure.
Rows and columns are kept as separate finite types. No plane database
or search through Latin squares is required. -/

namespace Extensions.Six
open Finset
noncomputable section

variable {u : ℕ}
private abbrev Seed (n : ℕ) := Fin n × Fin n
private abbrev Col (n : ℕ) := Fin (n+1)
private abbrev Sym (n : ℕ) := Fin n
private abbrev Point (n : ℕ) := (Fin n × Fin n) ⊕ Fin (n+1)
private abbrev Line (n : ℕ) := Option (Fin (n+1) × Fin n)
private abbrev Table (n : ℕ) := (Fin n × Fin n) → Fin (n+1) → Fin n

private def off {T : Type*} [DecidableEq T] (x y : T) : ℤ := if x = y then 0 else 1

private lemma off_eq {T : Type*} [DecidableEq T] (x y : T) :
    off x y = 1 - if x = y then 1 else 0 := by unfold off; split <;> norm_num

private lemma off_sum {T : Type*} [DecidableEq T] [Fintype T] (x : T) :
    ∑ y, off x y = (Fintype.card T : ℤ)-1 := by
  simp [off_eq,sum_sub_distrib]

private lemma off_pair {T : Type*} [DecidableEq T] [Fintype T] (x y : T) :
    (∑ z, off x z * off y z) = (Fintype.card T : ℤ) - 2 + if x = y then 1 else 0 := by
  simp_rw [off_eq,sub_mul,mul_sub]
  simp [sum_sub_distrib]
  split <;> ring

private def outside (f : Table u) : Line u → Point u → ℤ
  | none, Sum.inl _ => 1
  | none, Sum.inr _ => 0
  | some (i,a), Sum.inl z => off a (f z i)
  | some (i,_), Sum.inr j => off i j

variable (f : Table u) (bij : ∀ i j, i ≠ j → Function.Bijective (fun z => (f z i,f z j)))
variable (positive : 0 < u)
include bij positive

private lemma uniform (i : Col u) (g : Sym u → ℤ) :
    ∑ z, g (f z i) = (u:ℤ) * ∑ a, g a := by
  have ex : ∃ j : Col u, j ≠ i := by
    by_cases hz : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [hz] at this⟩
    exact ⟨⟨0,by omega⟩,by intro h; exact hz (congrArg Fin.val h.symm)⟩
  obtain ⟨j,ne⟩ := ex
  let e := Equiv.ofBijective _ (bij i j ne.symm)
  have h := e.sum_comp (fun p : Sym u × Sym u => g p.1)
  change (∑ z, g (f z i)) = _ at h
  rw [h,Fintype.sum_prod_type]
  simp [← mul_sum]

private def hits (f : Table u) (x y : Seed u) : ℤ :=
  ∑ i, if f x i = f y i then (1:ℤ) else 0

private lemma agreements (x y : Seed u) :
    hits f x y = 1 + if x = y then (u:ℤ) else 0 := by
  have bound (z : Seed u) : hits f x z ≤ 1 + if x = z then (u:ℤ) else 0 := by
    by_cases ne : x = z
    · simp [hits,ne,add_comm]
    rw [if_neg ne,add_zero]
    let s := univ.filter (fun i => f x i = f z i)
    have h : s.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra e
      exact ne ((bij i j e).1 (Prod.ext (mem_filter.mp hi).2 (mem_filter.mp hj).2))
    unfold hits
    rw [← sum_filter]
    simpa [s] using (show (s.card:ℤ) ≤ 1 by exact_mod_cast h)
  have count : (∑ z, hits f x z) = (u:ℤ)*u+u := by
    unfold hits
    rw [sum_comm]
    have inner (i : Col u) : (∑ z, if f x i = f z i then (1:ℤ) else 0) = (u:ℤ) := by
      rw [uniform f bij positive i (fun a => if f x i = a then 1 else 0)]
      simp
    simp only [inner,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    ring
  have target : (∑ z : Seed u, (1 + if x = z then (u:ℤ) else 0)) = (u:ℤ)*u+u := by
    simp [sum_add_distrib,Fintype.card_prod]
  apply le_antisymm (bound y)
  by_contra! h
  have lt := sum_lt_sum (s := univ) (f := hits f x)
    (g := fun z => (1:ℤ) + if x = z then (u:ℤ) else 0)
    (fun z _ => bound z) ⟨y,mem_univ _,h⟩
  rw [count,target] at lt
  exact lt_irrefl _ lt

private lemma total (i : Line u) : (∑ p, outside f i p) = (u:ℤ)^2 := by
  rw [Fintype.sum_sum_type]
  rcases i with _|⟨i,a⟩
  · simp [outside,Fintype.card_prod]
    ring
  simp only [outside]
  rw [uniform f bij positive i (off a),off_sum,off_sum]
  norm_num
  ring

private lemma row (l m : Line u) :
    (∑ p, outside f l p * outside f m p) = (u:ℤ)*(u-1) + if l = m then (u:ℤ) else 0 := by
  rw [Fintype.sum_sum_type]
  rcases l with _|⟨i,a⟩ <;> rcases m with _|⟨j,b⟩
  · simp [outside,Fintype.card_prod]
    ring
  · simp only [outside,one_mul,zero_mul, sum_const_zero]
    rw [uniform f bij positive j (off b),off_sum]
    simp
  · simp only [outside,mul_one,mul_zero, sum_const_zero]
    rw [uniform f bij positive i (off a),off_sum]
    simp
  simp only [outside]
  rw [off_pair]
  by_cases e : i = j
  · subst j
    rw [uniform f bij positive i (fun t => off a t * off b t),off_pair]
    by_cases h : a = b <;> simp [h] <;> ring
  let perm := Equiv.ofBijective _ (bij i j e)
  have he := perm.sum_comp (fun p : Sym u × Sym u => off a p.1 * off b p.2)
  change (∑ z, off a (f z i) * off b (f z j)) = _ at he
  rw [he,Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,off_sum]
  simp [e]
  ring

private lemma column (x y : Point u) :
    (∑ i, outside f i x * outside f i y) = (u:ℤ)*(u-1) + if x = y then (u:ℤ) else 0 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rcases x with x|i <;> rcases y with y|j
  · have eq (k : Col u) : (∑ a, outside f (some (k,a)) (.inl x) * outside f (some (k,a)) (.inl y)) =
        (u:ℤ)-2 + if f x k = f y k then 1 else 0 := by
      have sym (a b : Sym u) : off a b = off b a := by simp [off,eq_comm]
      simp only [outside]
      calc
        _ = ∑ a, off (f x k) a * off (f y k) a :=
          sum_congr rfl fun a _ => by rw [sym a (f x k),sym a (f y k)]
        _ = _ := by rw [off_pair]; norm_num
    have e := agreements f bij positive x y
    unfold hits at e
    simp only [eq,sum_add_distrib,e]
    by_cases h : x = y <;> simp [h,outside] <;> ring
  · have sym (a b : Sym u) : off a b = off b a := by simp [off,eq_comm]
    have eq (k : Col u) : ∑ a, off a (f x k) = (u:ℤ)-1 := by
      simp_rw [sym _ (f x k)]
      rw [off_sum]
      norm_num
    have ss : ∑ k, off k j = (u:ℤ) := by simp [off_eq,sum_sub_distrib]
    simp only [outside,← sum_mul,eq,← mul_sum,ss]
    simp
    ring
  · have eq (k : Col u) : ∑ a, off a (f y k) = (u:ℤ)-1 := by simp [off_eq,sum_sub_distrib]
    have ss : ∑ k, off k i = (u:ℤ) := by simp [off_eq,sum_sub_distrib]
    simp only [outside,← mul_sum,eq,← sum_mul,ss]
    simp
  · have sym (a b : Col u) : off a b = off b a := by simp [off,eq_comm]
    have ss : (∑ k, off k i * off k j) = ((u:ℤ)+1) - 2 + if i = j then 1 else 0 := by
      calc
        _ = ∑ k, off i k * off j k := sum_congr rfl fun k _ => by rw [sym k i,sym k j]
        _ = _ := by rw [off_pair]; simp
    simp only [outside,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,ss]
    by_cases e : i = j <;> simp [e] <;> ring_nf
    simp

omit bij positive

/-- A first-power Bruck--Ryser obstruction, starting with pairwise
bijections and making no assumption of linearity. -/
theorem excludes {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hu : u % 4 = 1 ∨ u % 4 = 2) (hd : p ∣ u) (hn : ¬ p^2 ∣ u) :
    ¬ Arrays.Tight (u+1) u := by
  rintro ⟨g,b⟩
  have pos : 0 < u := by omega
  exact Design.obstruction hp hu hd hn (by simp [Fintype.card_prod,add_assoc])
    (outside g) (total g b pos) (row g b pos) (column g b pos)

/-- No seven pairwise-bijective coordinates exist on two order-six seeds. -/
theorem six_impossible : ¬ Arrays.Tight 7 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact excludes (u := 6) (p := 3) (by decide) (by decide) (by decide) (by decide)

/-- The minimum unrestricted alphabet for seven columns is seven. -/
theorem seven_exact : Arrays.Tight 7 7 ∧ ∀ q, 2 ≤ q → Arrays.Tight 7 q → 7 ≤ q := by
  have pq : IsPrimePow (7:ℕ) := (isPrimePow_nat_iff _).mpr ⟨7,1,by decide,by decide,rfl⟩
  refine ⟨Arrays.of_prime_power pq (by decide),?_⟩
  intro q hq h
  have bound := Arrays.column_bound 7 q (by decide) hq h
  have ne : q ≠ 6 := fun e => six_impossible (e ▸ h)
  omega

/-- Exclude both the counting bound and the next possible order by
combining maximal-column obstructions and one-column completion. -/
theorem two_orders {n : ℕ} (hn : 3 ≤ n)
    (first : ¬ Arrays.Tight n (n-1)) (next : ¬ Arrays.Tight (n+1) n)
    (power : IsPrimePow (n+1)) :
    Arrays.Tight n (n+1) ∧ ∀ q, 2 ≤ q → Arrays.Tight n q → n+1 ≤ q := by
  refine ⟨Arrays.of_prime_power power (by omega),?_⟩
  intro q hq h
  have bound := Arrays.column_bound n q (by omega) hq h
  have a : q ≠ n-1 := fun e => first (e ▸ h)
  have b : q ≠ n := by
    rintro rfl
    exact next (Arrays.completion hq h)
  omega

/-- Order 21 is excluded at p=3 and order 22 at p=11. -/
theorem twenty_two :
    Arrays.Tight 22 23 ∧ ∀ q, 2 ≤ q → Arrays.Tight 22 q → 23 ≤ q := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply two_orders (n := 22) (by decide)
  · exact excludes (u := 21) (p := 3) (by decide) (by decide) (by decide) (by decide)
  · exact excludes (u := 22) (p := 11) (by decide) (by decide) (by decide) (by decide)
  exact (isPrimePow_nat_iff _).mpr ⟨23,1,by decide,by decide,rfl⟩

/-- Order 69 is excluded at p=3 and order 70 at p=7. -/
theorem seventy :
    Arrays.Tight 70 71 ∧ ∀ q, 2 ≤ q → Arrays.Tight 70 q → 71 ≤ q := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply two_orders (n := 70) (by decide)
  · exact excludes (u := 69) (p := 3) (by decide) (by decide) (by decide) (by decide)
  · exact excludes (u := 70) (p := 7) (by decide) (by decide) (by decide) (by decide)
  exact (isPrimePow_nat_iff _).mpr ⟨71,1,by decide,by decide,rfl⟩

end
end Extensions.Six
