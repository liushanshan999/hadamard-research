import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace TwinCompletion

theorem tailIdentity {R : Type} [CommRing R] (f : R) :
    (1 + f)^2 + (1 - f)^2 = 2 * (1 + f^2) := by ring

theorem rootChoices {K : Type} [CommRing K] [IsDomain K] (a b : K) :
    a^2 = b^2 ↔ a = b ∨ a = -b := by
  rw [← sub_eq_zero, sq_sub_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_comm

variable {G : Type} [AddCommGroup G] [Fintype G]

def conv (f : G → ℤ) (t : G) : ℤ := ∑ y, f y * f (t - y)

-- At shift 2x, the terms off the diagonal cancel in pairs modulo two.
theorem nonzeroAt (f : G → ℤ) (hinj : Function.Injective (fun x : G => x+x))
    (x : G) (h : (conv f (x+x) : ZMod 2) ≠ 0) : f x ≠ 0 := by
  intro hx
  apply h
  simp only [conv, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_ninvolution (fun y => x+x-y)
  · intro y
    rw [sub_sub_cancel, mul_comm (f (x+x-y) : ZMod 2)]
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · intro y hy he
    have hxy : x = y := hinj (sub_eq_iff_eq_add.mp he)
    rw [← hxy, hx, Int.cast_zero, zero_mul] at hy
    exact hy rfl
  · intro y
    exact Finset.mem_univ _
  · exact fun _ => sub_sub_cancel _ _

theorem symbolRecovery [DecidableEq G] (f : G → ℤ)
    (hinj : Function.Injective (fun x : G => x+x))
    (hs : ∀ x, f (-x) = f x)
    (h0 : conv f 0 = (Fintype.card G : ℤ) - 1)
    (hodd : ∀ t, t ≠ 0 → (conv f t : ZMod 2) ≠ 0) :
    f 0 = 0 ∧ ∀ x, x ≠ 0 → f x = 1 ∨ f x = -1 := by
  have norm : ∑ x, (f x)^2 = (Fintype.card G : ℤ) - 1 := by
    simpa only [conv, zero_sub, hs, sq] using h0
  let k : G → ℤ := fun x => if x = 0 then 0 else 1
  have bound (x : G) : 0 ≤ (f x)^2 - k x := by
    by_cases h : x = 0
    · simp only [k, if_pos h, sub_zero]
      exact sq_nonneg _
    have h2 : x+x ≠ 0 := fun e => h (hinj (by simpa using e : x+x = 0+0))
    have hn := nonzeroAt f hinj x (hodd _ h2)
    simp only [k, if_neg h]
    have hp : 0 < (f x)^2 := sq_pos_of_ne_zero hn
    omega
  have total : ∑ x, ((f x)^2 - k x) = 0 := by
    rw [Finset.sum_sub_distrib, norm]
    have step (x : G) : k x = 1 - (if x = 0 then 1 else 0) := by
      by_cases h : x = 0 <;> simp [k, h]
    simp [step, Finset.sum_sub_distrib]
  have point (x : G) : (f x)^2 = k x :=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => bound i)).mp
      total x (Finset.mem_univ x))
  constructor
  · simpa [k] using point 0
  · intro x hx
    apply (rootChoices (f x) 1).mp
    simpa [k, hx] using point x

-- The residue ring may be a product of fields, not necessarily a domain.
theorem sameSign {R : Type} [CommRing R] (z : R) (h : z^2 ≠ 0)
    (htwo : ∀ t : R, t+t = 0 → t = 0) (a b : Bool) :
    (if a then -z else z) = (if b then -z else z) ↔ a = b := by
  have hn : z ≠ -z := by
    intro e
    have hz := htwo z (add_eq_zero_iff_eq_neg.mpr e)
    exact h (by rw [hz]; ring)
  cases a <;> cases b <;> simp [hn, Ne.symm hn]

theorem pathLock {V : Type} (edge : V → V → Prop) (sign : V → Bool)
    (h : ∀ x y, edge x y → sign x = sign y) {u v : V}
    (path : Relation.ReflTransGen edge u v) : sign u = sign v := by
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h _ _ e)

-- Compatibility in a common quotient is sufficient for gluing two residues.
theorem glue {R : Type} [CommRing R] (a b u v : R) :
    (∃ x : R, u ∣ x-a ∧ v ∣ x-b) ↔ ∃ s t : R, b-a = u*s + v*t := by
  constructor
  · rintro ⟨x, ⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨s, -t, by rw [mul_neg, ← hs, ← ht]; ring⟩
  · rintro ⟨s, t, h⟩
    refine ⟨a+u*s, ⟨s, by ring⟩, ⟨-t, ?_⟩⟩
    rw [mul_neg, show a+u*s-b = u*s-(b-a) by ring, h]
    ring

-- A p-chain of length at most three has only simultaneous sign changes
-- on its nonzero summands. Zero terms can be padded in either short case.
theorem tripleLock {R : Type} [AddCommGroup R]
    (htwo : ∀ t : R, t+t = 0 → t = 0) (x y z : R) (h : x+y+z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hflip : -x + y + z = 0 ∨ -x + y - z = 0) :
    False := by
  rcases hflip with he | he
  · apply hx
    apply htwo
    rw [show x+x = (x+y+z)-(-x+y+z) by abel, h, he, sub_self]
  · apply hy
    apply htwo
    rw [show y+y = (x+y+z)+(-x+y-z) by abel, h, he, add_zero]

theorem recoverPower {R : Type} [CommRing R] (r : ℕ) (f w t : R)
    (hw : f^2 = w) (hf : f^(2*r+1) = t) : w^(r+1) = t*f := by
  rw [← hw, ← hf, ← pow_mul, show 2*(r+1) = 2*r+1+1 by omega, pow_succ]

theorem powerSquare {R : Type} [CommRing R] (r : ℕ) (w t : R)
    (hw : w^(2*r+1) = t^2) : (w^(r+1))^2 = t^2*w := by
  rw [← hw, ← pow_mul, show (r+1)*2 = 2*r+1+1 by omega, pow_succ]

theorem primeLift (p a b : ℤ) (hp : 0 < p) (hodd : p % 2 = 1)
    (ha : -p < a ∧ a < p) (hb : -p ≤ b ∧ b ≤ p)
    (hpar : a % 2 = b % 2) (hcong : p ∣ a-b) : a = b := by
  obtain ⟨k, hk⟩ := hcong
  have hklo : -1 ≤ k := by
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hp.le]
  have hkhi : k ≤ 1 := by
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hp.le]
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl <;>
    simp only [mul_neg, mul_one, mul_zero] at hk <;> omega

#print axioms tailIdentity
#print axioms rootChoices
#print axioms nonzeroAt
#print axioms symbolRecovery
#print axioms sameSign
#print axioms pathLock
#print axioms glue
#print axioms tripleLock
#print axioms recoverPower
#print axioms powerSquare
#print axioms primeLift
end TwinCompletion
