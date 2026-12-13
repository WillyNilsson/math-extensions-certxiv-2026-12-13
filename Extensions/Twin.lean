import Extensions.Partition

/-! A simultaneous partition certificate for two optional vertices.
Each resource with no terminal port consists of the pure helper pair.
The score and bonuses below are real, so the same inequalities can
be used before or after scaling capacities. -/
namespace Extensions.Twin

open Finset Partition
noncomputable section

variable {V : Type*} [DecidableEq V]
variable {A B S : Finset V} {P Q H J : Finset (Finset V)}

private lemma attainable (f : Finset V → ℝ) (S : Finset V) :
    ∃ P, Best f P S := by
  have hp : ∃ P, parts P S := by
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨∅,⟨by simp,by simp⟩,by simp [region]⟩
    exact ⟨{S},single_good h,single_region S⟩
  obtain ⟨P,hP⟩ := hp
  obtain ⟨Q,hQ,_⟩ := exists_best f hP
  exact ⟨Q,hQ⟩

def optimum (f : Finset V → ℝ) (S : Finset V) :=
  ∑ A ∈ (attainable f S).choose, f A

private lemma eq_opt (f : Finset V → ℝ) (h : Best f P S) :
    (∑ A ∈ P, f A) = optimum f S := by
  have u := (attainable f S).choose_spec
  exact le_antisymm (u.2 _ h.1) (h.2 _ u.1)

private lemma below (f : Finset V → ℝ) (h : parts P S) :
    ∑ A ∈ P, f A ≤ optimum f S :=
  (attainable f S).choose_spec.2 _ h

private lemma opt_pair (f : Finset V → ℝ) (h : Disjoint A B) :
    optimum f A + optimum f B ≤ optimum f (A∪B) := by
  obtain ⟨P,hp⟩ := attainable f A
  obtain ⟨Q,hq⟩ := attainable f B
  have cross : ∀ X ∈ P, ∀ Y ∈ Q, Disjoint X Y := by
    intro X hx Y hy
    exact (h.mono_left (hp.1.2 ▸ inside hx : X ⊆ A)).mono_right
      (hq.1.2 ▸ inside hy : Y ⊆ B)
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨v,hv⟩ := hp.1.1.live X hx
    exact disjoint_left.mp (cross X hx X hy) hv hv
  have part : parts (P∪Q) (A∪B) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro X hx
      rcases mem_union.mp hx with hx|hx
      · exact hp.1.1.live X hx
      exact hq.1.1.live X hx
    · intro X hx Y hy v hv hw
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact hp.1.1.unique X hx Y hy v hv hw
      · exact (disjoint_left.mp (cross X hx Y hy) hv hw).elim
      · exact (disjoint_left.mp (cross Y hy X hx) hw hv).elim
      exact hq.1.1.unique X hx Y hy v hv hw
    · have join : region (P∪Q) = region P ∪ region Q := by simp [region,union_biUnion]
      rw [join,hp.1.2,hq.1.2]
  rw [← eq_opt f hp,← eq_opt f hq,← sum_union dis]
  exact below f part

private lemma opt_sum (f : Finset V → ℝ) (g : Good P) :
    ∑ X ∈ P, optimum f X ≤ optimum f (region P) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    simpa only [sum_empty] using (below f (P:=∅) ⟨⟨by simp,by simp⟩,rfl⟩)
  | @insert A P ha ih =>
    have i := mem_insert_self A P
    have d := good_disjoint g i (subset_insert A P) ha
    have reg : region (insert A P) = A ∪ region P := by simp [region]
    rw [reg,sum_insert ha]
    exact le_trans (add_le_add le_rfl (ih (subgood g (subset_insert A P)))) (opt_pair f d)

private lemma live (g : Good P) (h : H ⊆ P) (ne : H.Nonempty) :
    (region H).Nonempty := by
  obtain ⟨A,hA⟩ := ne
  obtain ⟨x,hx⟩ := g.live _ (h hA)
  exact ⟨x,inside hA hx⟩

private lemma mono (a : Finset V → ℝ) (ha : Resource a) (sub : A ⊆ B) :
    a A ≤ a B := by
  have w := ha.merge A (B \ A) (by exact disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset sub] at w
  linarith only [w,ha.nn (B \ A)]


def liftScore (f a : Finset V → ℝ) (H : Finset (Finset V)) :=
  f (region H) + a (region H) - ∑ X ∈ H, f X

def Peak (f a : Finset V → ℝ) (P : Finset (Finset V)) (x : ℝ) :=
  (∃ H ⊆ P, H.Nonempty ∧ liftScore f a H = x) ∧
  ∀ H ⊆ P, H.Nonempty → liftScore f a H ≤ x

/-- The extra single-block scores can both be computed by mergers in
the very same optimal terminal partition. -/
theorem peak_exists (f a : Finset V → ℝ) (hS : S.Nonempty) (opt : Best f P S) :
    ∃ x, Peak f a P x := by
  obtain ⟨z,hz⟩ := hS
  obtain ⟨X,hX,_⟩ := in_region.mp (opt.1.2.symm ▸ hz : z ∈ region P)
  let L := P.powerset.filter Finset.Nonempty
  have hn : L.Nonempty :=
    ⟨{X}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hX),singleton_nonempty X⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image L (liftScore f a) hn
  obtain ⟨sub,ne⟩ := mem_filter.mp hA
  exact ⟨_,⟨A,mem_powerset.mp sub,ne,rfl⟩,fun H hs hl =>
    hmax H (mem_filter.mpr ⟨mem_powerset.mpr hs,hl⟩)⟩

private lemma peak_range (f a : Finset V → ℝ) (hS : S.Nonempty) (opt : Best f P S)
    (ha : Resource a) {x D : ℝ} (peak : Peak f a P x)
    (upper : ∀ H ⊆ P, H.Nonempty → liftScore f a H ≤ D) : 0 ≤ x ∧ x ≤ D := by
  obtain ⟨z,hz⟩ := hS
  obtain ⟨X,hX,_⟩ := in_region.mp (opt.1.2.symm ▸ hz : z ∈ region P)
  have a0 := peak.2 {X} (singleton_subset_iff.mpr hX) (singleton_nonempty X)
  rw [liftScore,single_region,sum_singleton] at a0
  obtain ⟨U,hu,nu,rfl⟩ := peak.1
  exact ⟨by linarith only [a0,ha.nn X],upper U hu nu⟩

/-- Restricting to a smaller ground set does not increase the maximum
extra score of a single rewarded block. -/
theorem restrict_bonus (f a : Finset V → ℝ) (hf : Intersecting f) (ha : Resource a)
    (opt : Best f P S) {x : ℝ}
    (upper : ∀ H ⊆ P, H.Nonempty → liftScore f a H ≤ x)
    (ne : A.Nonempty) (sub : A ⊆ S) :
    f A + a A ≤ optimum f A + x := by
  let H := P.filter (fun B => (A ∩ B).Nonempty)
  have hit : ∀ B ∈ H, (A ∩ B).Nonempty := fun _ h => (mem_filter.mp h).2
  have cov : A ⊆ region H := by
    intro v hv
    obtain ⟨B,hB,hu⟩ := in_region.mp (opt.1.2.symm ▸ sub hv : v ∈ region P)
    exact in_region.mpr ⟨B,mem_filter.mpr ⟨hB,v,mem_inter.mpr ⟨hv,hu⟩⟩,hu⟩
  have hsub : H ⊆ P := filter_subset _ _
  have g := subgood opt.1.1 hsub
  have z := union_gain f hf A g hit
  rw [union_eq_right.mpr cov] at z
  obtain ⟨Q,hq,e⟩ := split_parts f g hit cov
  obtain ⟨v,hv⟩ := ne
  obtain ⟨B,hB,_⟩ := in_region.mp (cov hv)
  have upper' := upper H hsub ⟨B,hB⟩
  unfold liftScore at upper'
  linarith only [upper',z,e,below f hq,mono a ha cov]


private lemma regions (hp : Good P) (hs : H ⊆ P) (ht : J ⊆ P) :
    region (H ∩ J) = region H ∩ region J := by
  ext x
  constructor
  · intro hx
    exact mem_inter.mpr ⟨subregion inter_subset_left hx,subregion inter_subset_right hx⟩
  intro hx
  obtain ⟨A,hA,hxA⟩ := in_region.mp (mem_inter.mp hx).1
  obtain ⟨B,hB,hxB⟩ := in_region.mp (mem_inter.mp hx).2
  obtain rfl := hp.unique A (hs hA) B (ht hB) x hxA hxB
  exact in_region.mpr ⟨_,mem_inter.mpr ⟨hA,hB⟩,hxA⟩

private lemma join_regions (H J : Finset (Finset V)) :
    region (H ∪ J) = region H ∪ region J := by simp [region,union_biUnion]

def Apart (f a b : Finset V → ℝ) (S : Finset V) (budget : ℝ) :=
  ∀ Q, parts Q S → ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B →
    (∑ X ∈ Q, f X) + a A + b B ≤ budget

private lemma disjoint_mergers (f a b : Finset V → ℝ) (hp : Best f P S)
    (hs : H ⊆ P) (ht : J ⊆ P) (hH : H.Nonempty) (hJ : J.Nonempty)
    (dis : Disjoint H J) {c : ℝ} (test : Apart f a b S c) :
    liftScore f a H + liftScore f b J ≤ c - optimum f S := by
  have x := live hp.1.1 hs hH
  have y := live hp.1.1 ht hJ
  have d : Disjoint (region H) (region J) := by
    rw [disjoint_iff_inter_eq_empty,← regions hp.1.1 hs ht,disjoint_iff_inter_eq_empty.mp dis]
    simp [region]
  have ne : region H ≠ region J := by
    intro same
    obtain ⟨v,hv⟩ := x
    exact disjoint_left.mp d hv (same ▸ hv)
  have both : parts {region H, region J} (region (H ∪ J)) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [x,y]
    · intro A hA B hB v hv hw
      simp only [mem_insert,mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
      · rfl
      · exact (disjoint_left.mp d hv hw).elim
      · exact (disjoint_left.mp d hw hv).elim
      · rfl
    · rw [join_regions]
      simp [region]
  have sub := union_subset hs ht
  obtain ⟨hQ,hdis⟩ := replace_parts hp.1 sub both
  have l := test _ hQ _ (mem_union_right _ (mem_insert_self _ _))
    _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) ne
  rw [sum_union hdis,sum_insert (by simpa using ne : region H ∉ ({region J} : Finset _)),
      sum_singleton] at l
  have e := sum_sdiff sub (f:=f)
  rw [sum_union dis] at e
  unfold liftScore
  linarith only [l,e,eq_opt f hp]


def Together (f g : Finset V → ℝ) (S : Finset V) (C : ℝ) :=
  ∀ Q, parts Q S → ∀ A ∈ Q, (∑ X ∈ Q, f X) + g A ≤ C

private lemma single (f g : Finset V → ℝ) (hf : Intersecting f) (hg : Resource g)
    (hp : Best f P S) (hS : S.Nonempty) {C : ℝ}
    (test : Together f g S C) (H : Finset (Finset V)) (hs : H ⊆ P)
    (hH : H.Nonempty) : liftScore f g H ≤ C - optimum f S := by
  have t := (single_iff_merges f g C hf hg hp hS).mp test H hs hH
  unfold liftScore
  linarith only [t,eq_opt f hp]

/-- Scores for distinct helpers are compatible even if their two best
mergers overlap. -/
theorem compatible (f a b g : Finset V → ℝ) (hf : Intersecting f)
    (ha : Resource a) (hb : Resource b) (hg : Resource g)
    (dom : ∀ X, a X + b X ≤ g X)
    (hp : Best f P S) (hS : S.Nonempty) {C c x y : ℝ} (hc : 0 ≤ c)
    (same : Together f g S C) (apart : Apart f a b S (C+c))
    (xa : Peak f a P x) (yb : Peak f b P y) :
    x+y ≤ C-optimum f S+c := by
  obtain ⟨H,hs,hH,rfl⟩ := xa.1
  obtain ⟨J,ht,hJ,rfl⟩ := yb.1
  by_cases d : Disjoint H J
  · linarith only [disjoint_mergers f a b hp hs ht hH hJ d apart]
  have ne : (H∩J).Nonempty := nonempty_iff_ne_empty.mpr
    (mt disjoint_iff_inter_eq_empty.mpr d)
  have ih := live hp.1.1 (inter_subset_left.trans hs) ne
  have f1 := (optimum_sub f hp (inter_subset_left.trans hs)).2
    {region (H ∩ J)} ⟨single_good ih,single_region _⟩
  rw [sum_singleton] at f1
  have add := hf (region H) (region J) (regions hp.1.1 hs ht ▸ ih)
  rw [← join_regions,← regions hp.1.1 hs ht] at add
  have all := single f g hf hg hp hS same (H ∪ J) (union_subset hs ht)
    (hH.mono subset_union_left)
  have l := mono a ha (subregion (subset_union_left : H ⊆ H ∪ J))
  have r := mono b hb (subregion (subset_union_right : J ⊆ H ∪ J))
  unfold liftScore at all ⊢
  linarith only [l,r,add,f1,all,dom (region (H∪J)),hc,(sum_union_inter : (∑ A ∈ H∪J, f A)+(∑ A ∈ H∩J, f A)=(∑ A ∈ H, f A)+(∑ A ∈ J, f A))]


/-- Spending an additional constant over the optimum on any subdomain. -/
private def Allows (f r : Finset V → ℝ) (S : Finset V) (x : ℝ) : Prop :=
  ∀ Q, Good Q → region Q ⊆ S → (∑ A ∈ Q, r A) ≤ optimum f (region Q) + x

private lemma allows_max {f r t : Finset V → ℝ} {x y : ℝ}
    (l : Allows f r S x) (h : Allows f t S y) :
    Allows f (fun A => max (r A) (t A)) S (x+y) := by
  intro Q g insideQ
  let L := Q.filter (fun A => t A ≤ r A)
  let H := Q \ L
  have ls : L ⊆ Q := filter_subset _ _
  have hs : H ⊆ Q := sdiff_subset
  have join : region H ∪ region L = region Q := by
    rw [← join_regions,sdiff_union_of_subset ls]
  have dis : Disjoint (region H) (region L) := by
    rw [disjoint_iff_inter_eq_empty,← regions g hs ls]
    have eq : H ∩ L = ∅ := by simp [H]
    rw [eq]
    simp [region]
  have e := opt_pair f dis
  rw [join] at e
  have a := l L (subgood g ls) ((subregion ls).trans insideQ)
  have b := h H (subgood g hs) ((subregion hs).trans insideQ)
  have hL : ∑ A ∈ L, max (r A) (t A) = ∑ A ∈ L, r A :=
    sum_congr rfl fun _ ha => max_eq_left (mem_filter.mp ha).2
  have hH : ∑ A ∈ H, max (r A) (t A) = ∑ A ∈ H, t A := by
    apply sum_congr rfl
    intro A ha
    obtain ⟨aa,bb⟩ := mem_sdiff.mp ha
    exact max_eq_right (le_of_not_ge (fun h => bb (mem_filter.mpr ⟨aa,h⟩)))
  have eq := sum_sdiff ls (f:=fun A => max (r A) (t A))
  rw [← eq, hL,hH]
  linarith only [e,a,b]

private lemma group (f a : Finset V → ℝ) (ha : Resource a)
    {k x p : ℝ} (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    (h0 : f ∅ ≤ k)
    (block : ∀ A : Finset V, A.Nonempty → A ⊆ S → f A+a A ≤ optimum f A+x)
    (minp : min k x ≤ p) :
    Allows f (fun X => f X+a X-p) S (max 0 (x-p)) := by
  intro Q g sub
  by_cases pay : x ≤ p
  · have one : ∀ A ∈ Q, f A + a A - p ≤ optimum f A := by
      intro A h
      linarith only [pay,block A (g.live A h) ((inside h).trans sub)]
    exact (le_trans (sum_le_sum one) (opt_sum f g)).trans (le_add_of_nonneg_right (le_max_left _ _))
  have pk : k ≤ p := (min_le_iff.mp minp).resolve_right pay
  rcases Q.eq_empty_or_nonempty with emp|ne
  · subst Q
    have e := below f (P:=∅) ⟨⟨by simp,by simp⟩,(rfl : region ∅ = region ∅)⟩
    rw [sum_empty] at e ⊢
    exact le_trans e (le_add_of_nonneg_right (le_max_left _ _))
  have u := cap_merge f p hf (h0.trans pk) g ne
  have v := merge_resource a ha g
  have z := block (region Q) (live g (by exact le_rfl) ne) sub
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [u,v,z,le_max_right (0:ℝ) (x-p)]


def singleGain (f a b : Finset V → ℝ) (p q : ℝ) (X : Finset V) :=
  max (f X) (max (f X+a X-p) (f X+b X-q))

def doubleGain (f a b g : Finset V → ℝ) (w p q : ℝ) (X : Finset V) :=
  max (singleGain f a b p q X) (f X+g X-w)

private lemma nonneg_peak (f a g : Finset V → ℝ) (hf : Intersecting f)
    (ha : Resource a) (hg : Resource g) (dom : ∀ X, a X ≤ g X)
    (hp : Best f P S) (hS : S.Nonempty) {C x : ℝ}
    (same : Together f g S C) (xa : Peak f a P x) :
    0 ≤ x ∧ x ≤ C-optimum f S := by
  apply peak_range f a hS hp ha xa
  intro H hs hl
  have w := single f g hf hg hp hS same H hs hl
  unfold liftScore at w ⊢
  linarith only [w,dom (region H)]

private lemma arithmetic {k D x y c : ℝ} (hk : 0 ≤ k)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (dx : x ≤ D) (dy : y ≤ D)
    (room : x+y ≤ D+c) (hc : 0 ≤ c) :
    let w := min k D
    let q := min k y
    let p := max (min k x) (w-q)
    0 ≤ q ∧ q ≤ w ∧ 0 ≤ p ∧ p ≤ w ∧ w ≤ p+q ∧
      p+q+max 0 (x-p)+max 0 (y-q) ≤ D+c := by
  intro w q p
  have hn : 0 ≤ q := le_min hk ny
  have qw : q ≤ w := min_le_min le_rfl dy
  have np : 0 ≤ p := le_trans (le_min hk nx) (le_max_left _ _)
  have wp : w-q ≤ p := le_max_right _ _
  have wk : w ≤ k := min_le_left _ _
  have wd : w ≤ D := min_le_right _ _
  have pw : p ≤ w := max_le (min_le_min le_rfl dx) (by linarith)
  refine ⟨hn,qw,np,pw,by linarith,?_⟩
  have qy : q ≤ y := min_le_right _ _
  rw [max_eq_right (sub_nonneg.mpr qy)]
  rcases le_total p x with px|px
  · rw [max_eq_right (sub_nonneg.mpr px)]
    linarith
  rw [max_eq_left (sub_nonpos.mpr px)]
  rcases le_total k y with ky|ky
  · have eq : q=k := min_eq_left ky
    have pe : p ≤ x := max_le (min_le_right _ _) (by linarith)
    linarith
  have eq : q=y := min_eq_right ky
  have pe : p ≤ max x (w-q) := max_le_max (min_le_right _ _) le_rfl
  rcases le_total x (w-q) with L|L
  · rw [max_eq_right L] at pe
    linarith
  rw [max_eq_left L] at pe
  linarith

private lemma take_max {r t s : Finset V → ℝ} {S : Finset V} {x y : ℝ}
    (le : ∀ X : Finset V, X.Nonempty → X ⊆ S → s X ≤ t X)
    (allow : Allows r t S y) (cost : y ≤ x) :
    ∀ Q, parts Q S → (∑ A ∈ Q, s A) ≤ optimum r S+x := by
  intro Q hQ
  have u := allow Q hQ.1 hQ.2.subset
  rw [hQ.2] at u
  exact le_trans (sum_le_sum (fun A h => le A (hQ.1.live A h)
    ((inside h).trans hQ.2.subset))) (u.trans (by linarith))


/-- Given the two ordinary tests, the explicit four type masses
(k-w, w-q, w-p, p+q-w) are nonnegative. They meet the worst
disconnected and connected marked-partition rows simultaneously. -/
theorem certificate (f a b g : Finset V → ℝ)
    (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    (ha : Resource a) (hb : Resource b) (hg : Resource g)
    (dom : ∀ X, a X+b X ≤ g X)
    (hp : Best f P S) (hS : S.Nonempty) {k C c x y : ℝ}
    (hk : 0 ≤ k) (hc : 0 ≤ c) (h0 : f ∅ ≤ k)
    (same : Together f g S C) (apart : Apart f a b S (C+c))
    (xa : Peak f a P x) (yb : Peak f b P y) :
    let w := min k (C-optimum f S)
    let q := min k y
    let p := max (min k x) (w-q)
    0 ≤ k-w ∧ 0 ≤ w-q ∧ 0 ≤ w-p ∧ 0 ≤ p+q-w ∧
    ∀ Q, parts Q S →
      (∑ A ∈ Q, singleGain f a b p q A) ≤ C+c-p-q ∧
      (∑ A ∈ Q, doubleGain f a b g w p q A) ≤ C-w := by
  intro w q p
  have fi : Intersecting f := fun A B _ => hf A B
  have ga (X) : a X ≤ g X := by linarith only [dom X,hb.nn X]
  have gb (X) : b X ≤ g X := by linarith only [dom X,ha.nn X]
  obtain ⟨nx,dx⟩ := nonneg_peak f a g fi ha hg ga hp hS same xa
  obtain ⟨ny,dy⟩ := nonneg_peak f b g fi hb hg gb hp hS same yb
  have room := compatible f a b g fi ha hb hg dom hp hS hc same apart xa yb
  obtain ⟨_,qw,_,pw,wj,pay⟩ := arithmetic hk nx ny dx dy room hc
  change q ≤ w at qw
  change p ≤ w at pw
  change w ≤ p+q at wj
  change p+q+max 0 (x-p)+max 0 (y-q) ≤ C-optimum f S+c at pay
  have wk : w ≤ k := min_le_left _ _
  have wd : w ≤ C-optimum f S := min_le_right _ _
  have pa : min k x ≤ p := le_max_left _ _
  have qb : min k y ≤ q := le_rfl
  refine ⟨sub_nonneg.mpr wk,sub_nonneg.mpr qw,sub_nonneg.mpr pw,sub_nonneg.mpr wj,?_⟩
  have ax : ∀ X : Finset V, X.Nonempty → X ⊆ S → f X+a X ≤ optimum f X+x :=
    fun _ => restrict_bonus f a fi ha hp xa.2
  have bx : ∀ X : Finset V, X.Nonempty → X ⊆ S → f X+b X ≤ optimum f X+y :=
    fun _ => restrict_bonus f b fi hb hp yb.2
  have gx : ∀ X : Finset V, X.Nonempty → X ⊆ S →
      f X+g X ≤ optimum f X+(C-optimum f S) :=
    fun _ => restrict_bonus f g fi hg hp (single f g fi hg hp hS same)
  have f0 : Allows f f S 0 := by
    intro Q hQ _
    rw [add_zero]
    exact below f ⟨hQ,rfl⟩
  have z0 : Allows f (optimum f) S 0 := by
    intro Q hQ _
    rw [add_zero]
    exact opt_sum f hQ
  have ga1 := group f a ha hf h0 ax pa
  have gb1 := group f b hb hf h0 bx qb
  have gg := group f g hg hf h0 gx (le_refl w)
  intro Q hQ
  constructor
  · have u := allows_max f0 (allows_max ga1 gb1) Q hQ.1 hQ.2.subset
    rw [hQ.2] at u
    unfold singleGain
    linarith only [pay,u]
  · have big : ∀ X : Finset V, X.Nonempty → X ⊆ S →
        doubleGain f a b g w p q X ≤ max (optimum f X) (f X+g X-w) := by
      intro X ne sub
      have u := below f (P:={X}) ⟨single_good ne,single_region X⟩
      rw [sum_singleton] at u
      refine max_le (max_le (le_max_of_le_left u) (max_le ?_ ?_)) (le_max_right _ _)
      · rcases min_le_iff.mp pa with ka|ka
        · exact le_max_of_le_right (by linarith only [ka,ga X,wk])
        exact le_max_of_le_left (by linarith only [ka,ax X ne sub])
      · rcases min_le_iff.mp qb with kb|kb
        · exact le_max_of_le_right (by linarith only [kb,gb X,wk])
        exact le_max_of_le_left (by linarith only [kb,bx X ne sub])
    have u := take_max big (allows_max z0 gg) (x:=C-optimum f S-w)
      (by rw [zero_add,max_eq_right (sub_nonneg.mpr wd)]) Q hQ
    linarith only [u]


def Whole (x : ℝ) := ∃ z : ℤ, (z:ℝ) = x

private lemma Whole.add {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (x+y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r+s,by simp⟩

private lemma Whole.sub {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r-s,by simp⟩

private lemma Whole.minimum {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

private lemma Whole.maximum {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

private lemma Whole.natural {x : ℝ} (a : Whole x) (nn : 0 ≤ x) :
    ∃ n : ℕ, (n:ℝ) = x := by
  obtain ⟨z,rfl⟩ := a
  have n : 0 ≤ z := by exact_mod_cast nn
  exact ⟨z.toNat,by exact_mod_cast Int.toNat_of_nonneg n⟩

private lemma whole_sum {f : Finset V → ℝ} (h : ∀ X, Whole (f X)) (P : Finset (Finset V)) :
    Whole (∑ A ∈ P, f A) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert X P n ih =>
    rw [sum_insert n]
    exact (h X).add ih

private lemma peak_whole {f a : Finset V → ℝ} {x : ℝ}
    (hf : ∀ X, Whole (f X)) (ha : ∀ X, Whole (a X)) (p : Peak f a P x) : Whole x := by
  obtain ⟨H,_,_,rfl⟩ := p.1
  exact ((hf _).add (ha _)).sub (whole_sum hf H)

/-- The profile from the two ordinary tests is integral for integral
data. Its four entries count neither, first only, second only and both. -/
theorem whole_profile (f a b g : Finset V → ℝ)
    (hf : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    (ha : Resource a) (hb : Resource b) (hg : Resource g)
    (dom : ∀ X, a X+b X ≤ g X)
    (S : Finset V) (hS : S.Nonempty) (k : ℕ) {C c : ℝ}
    (hc : 0 ≤ c) (h0 : f ∅ ≤ k)
    (wf : ∀ X, Whole (f X)) (wa : ∀ X, Whole (a X)) (wb : ∀ X, Whole (b X))
    (wC : Whole C) (same : Together f g S C) (apart : Apart f a b S (C+c)) :
    ∃ i j l n : ℕ, i+j+l+n=k ∧
    ∀ Q, parts Q S →
      (∑ X ∈ Q, singleGain f a b (j+n) (l+n) X) ≤ C+c-(j+n)-(l+n) ∧
      (∑ X ∈ Q, doubleGain f a b g (j+l+n) (j+n) (l+n) X) ≤ C-(j+l+n) := by
  obtain ⟨P,hP⟩ := attainable f S
  obtain ⟨x,hx⟩ := peak_exists f a hS hP
  obtain ⟨y,hy⟩ := peak_exists f b hS hP
  have aux := certificate f a b g hf ha hb hg dom hP hS (Nat.cast_nonneg k) hc h0 same apart hx hy
  let w := min (k:ℝ) (C-optimum f S)
  let q := min (k:ℝ) y
  let p := max (min (k:ℝ) x) (w-q)
  have wk : Whole k := ⟨k,by simp⟩
  have wi : Whole w := wk.minimum (wC.sub (whole_sum wf _))
  have qi : Whole q := wk.minimum (peak_whole wf wb hy)
  have pi : Whole p := (wk.minimum (peak_whole wf wa hx)).maximum (wi.sub qi)
  obtain ⟨i,ei⟩ := (wk.sub wi).natural aux.1
  obtain ⟨j,ej⟩ := (wi.sub qi).natural aux.2.1
  obtain ⟨l,el⟩ := (wi.sub pi).natural aux.2.2.1
  obtain ⟨n,en⟩ := ((pi.add qi).sub wi).natural aux.2.2.2.1
  have total : (i:ℝ)+j+l+n=k := by linarith only [ei,ej,el,en]
  have rw' : (j:ℝ)+l+n=w := by linarith only [ej,el,en]
  have rp : (j:ℝ)+n=p := by linarith only [ej,en]
  have rq : (l:ℝ)+n=q := by linarith only [el,en]
  refine ⟨i,j,l,n,by exact_mod_cast total,fun Q hQ => ?_⟩
  rw [rw',rp,rq]
  exact aux.2.2.2.2 Q hQ

end
end Extensions.Twin
