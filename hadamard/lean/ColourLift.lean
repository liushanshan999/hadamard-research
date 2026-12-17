import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ColourLift

theorem edge (x y a : ℤ) (ha : a = 1 ∨ a = -1) :
    a*(1-2*x)*(1-2*y) % 4 = (a-2*(x+y)) % 4 := by
  have h : a*(1-2*x)*(1-2*y) = a-2*a*(x+y)+4*(a*x*y) := by ring
  rw [h]
  rcases ha with rfl|rfl <;> omega

theorem orientation (s t d z : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : s+t+2*d+4*z=0) :
    (d%2=0 ∧ s= -t) ∨ (d%2=1 ∧ s=t) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> omega

theorem pairCount {I : Type} (l : Finset I) (w : I → ℤ)
    (h : ∀ i ∈ l, w i = 1 ∨ w i = -1) :
    ∑ i ∈ l, w i = (l.card:ℤ)-2*(∑ i ∈ l, (1-w i)/2) := by
  classical
  have step : ∀ i ∈ l, w i = 1-2*((1-w i)/2) := by
    intro i hi
    rcases h i hi with a|a <;> omega
  rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem pathSign (s d b : ℤ) (hs : s=1 ∨ s= -1) :
    (1+s+2*(d-2*b))%4=0 ↔ s=2*(d%2)-1 := by
  rcases hs with rfl|rfl <;> omega

theorem pathResidual (s d b : ℤ) (hs : s=2*(d%2)-1) :
    1+s+2*(d-2*b) = 4*((d+1)/2-b) := by omega

theorem modEight (s d b : ℤ) (hs : s=2*(d%2)-1) :
    (1+s+2*(d-2*b))%8=0 ↔ ((d+1)/2)%2=b%2 := by omega

theorem digit (d : ℤ) :
    ((d+1)/2)%2 = (d+d*(d-1)/2)%2 := by
  let k := d/4
  have h : d=4*k ∨ d=4*k+1 ∨ d=4*k+2 ∨ d=4*k+3 := by unfold k; omega
  rcases h with h|h|h|h <;> rw [h] <;> ring_nf <;> omega

#print axioms edge
#print axioms orientation
#print axioms pairCount
#print axioms pathSign
#print axioms pathResidual
#print axioms modEight
#print axioms digit
end ColourLift
