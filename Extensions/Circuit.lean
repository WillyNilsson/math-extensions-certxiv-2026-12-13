import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-! Exact amplitudes of the coherent Bell-basis construction.
A pair of Boolean coordinates labels one local Bell output. We scale
amplitudes by eight to work entirely in the integers. -/
namespace Extensions.Circuit
open Finset
noncomputable section

abbrev Label := Bool × Bool
abbrev Key := Label × Label

def plus (x y : Label) : Label := (x.1 ^^ y.1,x.2 ^^ y.2)

def sign (x y : Bool) : ℤ := if x && y then -1 else 1

/-- Bell change of basis, scaled by sqrt(2). -/
def entry (p q : Bool) (x : Label) : ℤ :=
  if (p ^^ q) = x.2 then sign x.1 p else 0

def amplitude (x y z : Label) : ℤ :=
  ∑ p : Bool, ∑ q : Bool, ∑ r : Bool, entry r p x * entry p q y * entry q r z

def phase (x y : Label) : ℤ :=
  sign y.1 x.2 * sign (x.1 ^^ y.1) (x.2 ^^ y.2)

def dec0 (y z : Label) : Key := (plus y z,y)
def dec1 (x z : Label) : Key := (x,plus x z)
def dec2 (x y : Label) : Key := (x,y)

theorem interference (x y z : Label) :
    amplitude x y z = if z=plus x y then 2 * phase x y else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨e,f⟩
  simp only [amplitude,Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem recover (x y : Label) :
    dec0 y (plus x y) = (x,y) ∧ dec1 x (plus x y) = (x,y) ∧
    dec2 x y = (x,y) ∧ phase x y * phase x y = 1 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def decoded (u v w : Key) : ℤ :=
  ∑ x : Label, ∑ y : Label, ∑ z : Label,
    if dec0 y z = u ∧ dec1 x z = v ∧ dec2 x y = w
    then amplitude x y z * phase w.1 w.2 else 0

/-- All 4096 coefficients after fan-out, ideal delivery, local
decoding and a diagonal sign at the third terminal. Dividing by
eight gives 1/4 at the 16 diagonal positions and zero elsewhere. -/
theorem four_ghz (u v w : Key) :
    decoded u v w = if u=v ∧ v=w then 2 else 0 := by
  have slice (x y : Label) :
      (∑ z : Label, if dec0 y z = u ∧ dec1 x z = v ∧ dec2 x y = w
        then amplitude x y z * phase w.1 w.2 else 0) =
      if (x,y)=w then (if u=v ∧ v=w then 2 else 0) else 0 := by
    rw [sum_eq_single (plus x y)]
    · obtain ⟨a,b,c,d⟩ := recover x y
      rw [a,b,c,interference,if_pos rfl]
      by_cases hw : (x,y)=w
      · subst w
        simp only [mul_assoc,d,mul_one,if_true]
        have e : (x,y)=u ∧ (x,y)=v ∧ True ↔ u=v ∧ v=(x,y) := by
          constructor
          · rintro ⟨hu,hv,_⟩
            exact ⟨hu.symm.trans hv,hv.symm⟩
          rintro ⟨rfl,rfl⟩
          simp
        simp only [e]
      simp [hw]
    · intro z _ h
      rw [interference,if_neg h]
      simp
    simp
  unfold decoded
  simp_rw [slice]
  rcases w with ⟨r,s⟩
  simp only [Prod.mk.injEq, ite_and]
  rw [sum_eq_single r]
  · simp
  · intro j _ hj
    simp [hj]
  simp


/-- Pad encryption is a bijection for each public-link label word.
The pad has two bits on each of the six outward incidences. -/
theorem ciphertext (labels : Fin 6 → Label) :
    Function.Bijective (fun p : Fin 6 → Label => fun i => plus (labels i) (p i)) := by
  apply Function.Involutive.bijective
  intro p
  funext i
  simp [plus]

/-- Exactly one label triple per two free labels survives. Squared
amplitude numerator four divided by 64 gives a uniform secret. -/
theorem measured (x y z : Label) :
    (amplitude x y z)^2 = if z=plus x y then 4 else 0 := by
  rw [interference]
  have e := (recover x y).2.2.2
  split
  · rw [mul_pow,pow_two (phase _ _),e]
    norm_num
  norm_num

end
end Extensions.Circuit
