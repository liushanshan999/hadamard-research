import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace CycleShell

theorem thresholdSum (p k : ℤ) (hk : 0 ≤ k)
    (hp : p = 4*k+1 ∨ p = 4*k-1) :
    p^2-1 ≤ 8*(k*(p+3)-2*k*(k+1)) := by
  rcases hp with h|h <;> rw [h] <;> nlinarith

theorem averageDrop (p : ℤ) (hp : 304 ≤ p) :
    12*10*p < p^2-1 ∧ 8*10*p < p^2-1 := by
  constructor <;> nlinarith

theorem someZero (k p : ℤ) (hp : 1 < p) (hk : k ≤ 3) :
    2*(p^2-1)+k*(p^2-1)+12*p^2-6*(p^2-1) ≤ 12*p^2-(p^2-1) := by
  nlinarith [mul_nonneg (show 0 ≤ 3-k by omega) (show 0 ≤ p^2-1 by nlinarith)]

theorem blockParity (p k : ℤ) (hp : p % 2 = 1) (hm : k*p % 4 = 0)
    (hl : 0 ≤ k) (hu : k ≤ 4) : k = 0 ∨ k = 4 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] at hm <;> omega

theorem glueWeight (p : ℤ) (hp : 304 ≤ p) : 3*p < 4*(p-10) := by omega

theorem rootDegree (d : ℤ) (hd : 2*d ≤ 8*3) : d ≤ 12 := by omega

theorem negativeDegree (k : ℤ) (h : 9*k^2 ≤ 5*(28*k+k^2)) : k ≤ 35 := by
  by_contra ht
  nlinarith

theorem lineCount (n b c : ℤ) (hb : b ≤ 3*(c+27))
    (hc : 2*c ≤ 60*(3*n)) : b ≤ 270*n+81 := by omega

theorem traceBound (n b t : ℤ) (hn : 31 ≤ n) (hb : b ≤ 270*n+81)
    (ht : 9*t ≤ n*(18+96+2*b)) : t ≤ 61*n^2 := by
  nlinarith

theorem spectralBound (t r k m : ℤ) (hs : t = 2*(k+r))
    (hk : 3*k ≤ k+r) (hr : r ≤ m) : t ≤ 3*m := by omega

theorem rootTerm (p : ℤ) (hp : 304 ≤ p) :
    0 < 2*(4*p-24)*p-p^2 := by nlinarith

theorem impossible (c lo d r n : ℤ) (hc : lo ≤ c) (hr : r ≤ 3*n)
    (hu : c*d*d ≤ 2^48*(d+r)) (hl : 2^48*(d+3*n) < lo*d*d) : False := by
  have := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg d)
  linarith

#print axioms thresholdSum
#print axioms averageDrop
#print axioms someZero
#print axioms blockParity
#print axioms glueWeight
#print axioms rootDegree
#print axioms negativeDegree
#print axioms lineCount
#print axioms traceBound
#print axioms spectralBound
#print axioms rootTerm
#print axioms impossible
end CycleShell
