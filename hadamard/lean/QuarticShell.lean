import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace QuarticShell

theorem midpoint (m o e : ℤ) (hm : m ≤ o) (he : 0 ≤ e)
    (hp : e % 2 = 0) (hs : o + e = m + 2) :
    (o = m + 2 ∧ e = 0) ∨ (o = m ∧ e = 2) := by omega

theorem perpendicular (m dot : ℤ)
    (h : m + 2 + 2 * dot = m + 2) : dot = 0 := by omega

theorem projectedD (r p : ℤ) (hp : 0 < p)
    (h : 4*p*r ≤ 3*p*(r+32)+36*p) : r ≤ 132 := by
  by_contra hn
  have : 0 < p*(r-132) := mul_pos hp (by omega)
  linarith

theorem centerBound (v h : ℤ) (hv : 727 ≤ v) (hh : h ≤ 3*v+1) :
    64*v ≤ 65*(4*v-h-1) := by omega

theorem neighborBound (v u s : ℤ)
    (h : v*s ≤ 2*v+12*v+u) :
    4*v+12*v+2*v+v*s ≤ 32*v+u := by omega

theorem varianceBound (u a : ℤ)
    (h : a^2 ≤ 2^49*u) (hu : 10000*2^49 ≤ u) : 100*a ≤ u := by
  have hp := mul_nonneg (show 0 ≤ u-10000*2^49 by linarith)
    (show 0 ≤ u by linarith)
  by_contra hn
  have ht := mul_pos (show 0 < 100*a-u by linarith)
    (show 0 < 100*a+u by linarith)
  linarith

theorem secondShell (c m d k r : ℤ) (hd : 0 < d)
    (hm : 0 < m) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hl : d*c ≤ m) (hu : m*m ≤ k*(m+c*r)) :
    c*d*d ≤ k*(d+r) := by
  have h1 := mul_le_mul_of_nonneg_left hu hd.le
  have h2 := mul_le_mul_of_nonneg_right hl (mul_nonneg hk hr)
  have h3 := mul_le_mul_of_nonneg_right hl (mul_nonneg hd.le hm.le)
  by_contra hn
  have h4 := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hm
  linarith

theorem polynomialOrder (n : ℤ) (hn : 2908 ≤ n) :
    0 < (2*n-72)*(2*n-48)-(2*n*(n-1)-96*n+1176) := by
  nlinarith [sq_nonneg (n-100)]

theorem oneSlot (n h v : ℤ) (hn : 0 < n)
    (htr : 4*v*n*n ≤ (h+1)*n*(32*v+n)) :
    (4*v-h-1)*n ≤ (h+1)*32*v := by
  by_contra neg
  have h3 := mul_pos hn (show 0 < (4*v-h-1)*n-(h+1)*32*v by linarith)
  linarith

theorem cubicRank (t r k m : ℤ) (hs : t = 2*(k+r))
    (hk : 64*k ≤ 27*(k+r)) (hr : r ≤ m) : 37*t ≤ 128*m := by omega

#print axioms midpoint
#print axioms perpendicular
#print axioms projectedD
#print axioms centerBound
#print axioms neighborBound
#print axioms varianceBound
#print axioms secondShell
#print axioms polynomialOrder
#print axioms oneSlot
#print axioms cubicRank
end QuarticShell
