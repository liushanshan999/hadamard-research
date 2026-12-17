import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace CubicShell

theorem oneCoset (x y a b : ℤ) (hx : x ≤ 3) (hy : y ≤ 3)
    (hs : a+b = 2*x+2*y) (hb : 0 ≤ b) (ho : a%2 = 1 → 12 < a) :
    a%2 = 0 := by omega

theorem cubicKernel (t : ℤ) (hl : -3 ≤ t) (hu : t ≤ 3) :
    t^3-t = if t = 3 then 24 else if t = -3 then -24 else
      if t = 2 then 6 else if t = -2 then -6 else 0 := by
  have : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases this with h|h|h|h|h|h|h <;> subst t <;> decide

theorem orbitBound (regular exceptional kr ke rank : ℤ)
    (hc : 3*kr ≤ 2*regular) (he : 128*ke ≤ 99*exceptional)
    (hr : 2*rank = regular+exceptional-kr-ke) :
    128*(regular+exceptional) ≤ 768*rank + 41*exceptional := by omega

theorem shellBound (d roots v others shell rank : ℤ)
    (h0 : 0 ≤ d*roots)
    (hv : 9*v ≤ 8*(d*roots)) (ho : 7*others ≤ 32*(d*roots))
    (hr : 128*shell ≤ 768*rank + 41*(v+others))
    (hs : 6*rank ≤ d*(d+1)*(d+2)) :
    4*shell ≤ 4*(d*(d+1)*(d+2)) + 7*(d*roots) := by
  linarith

theorem cubicGap (d : ℤ) (hd : 609 ≤ d) :
    3*d*(d+1)*(d+2) <
      4*d*(d^2-69*d+1208)-3*(64*(2*d*(d-23))-8192*d+64^3) := by
  have h : 0 ≤ d-609 := by omega
  have h3 := mul_nonneg (sq_nonneg (d-609)) h
  have eq : 4*d*(d^2-69*d+1208)-3*(64*(2*d*(d-23))-8192*d+64^3)
      - 3*d*(d+1)*(d+2) =
      (d-609)^2*(d-609) + 1158*(d-609)^2 + 336035*(d-609) + 245214 := by ring
  linarith [sq_nonneg (d-609)]

theorem deficit (d roots shell b : ℤ) (hr : 0 ≤ roots)
    (ht : 3*shell = 4*d*(d^2-69*d+1208)+6*(d-24)*roots-3*b)
    (hi : b ≤ 64*(2*d*(d-23)+roots)-8192*d+64^3)
    (hu : 4*shell ≤ 4*(d*(d+1)*(d+2)) + 7*(d*roots)) : d ≤ 608 := by
  by_contra hc
  have hd : 609 ≤ d := by omega
  have hp := mul_nonneg (show 0 ≤ d-448 by omega) hr
  linarith [cubicGap d hd]

theorem orbitLift (p h f k : ℤ) (hp : 613 ≤ p)
    (hh : 4*p-608 ≤ h ∧ h ≤ 4*p) (hf : 0 ≤ f ∧ f ≤ 4)
    (ho : h = k*p+f) : h = 4*p := by
  by_cases hk : k ≤ 3
  · nlinarith
  have : 4 ≤ k := by omega
  nlinarith

#print axioms oneCoset
#print axioms cubicKernel
#print axioms orbitBound
#print axioms shellBound
#print axioms cubicGap
#print axioms deficit
#print axioms orbitLift
end CubicShell
