import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace OddLayers

theorem midpoint (a b m : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b = m) (hm : m%2 = 1)
    (oa : a%2 = 1 → m ≤ a) (ob : b%2 = 1 → m ≤ b) : a = 0 ∨ b = 0 := by
  omega

theorem flip (x y t w : ℤ) (hx : x%2 = 1) (ht : t%2 = x%2)
    (hw : w%4 = 0) (hy : y = x+2*t+w) : y%4 ≠ x%4 ∧ y%2 = 1 := by
  omega

theorem layerCount (classes oddClasses hits vectors : ℕ)
    (hc : classes = 2*oddClasses) (hp : 2*hits ≤ oddClasses)
    (hv : vectors ≤ 2*hits) : 2*vectors ≤ classes := by omega

theorem roots (n d a : ℤ) :
    2*n*(n-1)-4*d*(n-12)+a =
    2*(n-d)*(n-d-1)+2*d*(23-d)+a := by ring

theorem firstRow (n h a : ℤ) (hn : 2908 ≤ n) (hh : 0 ≤ h)
    (ha : a ≤ 2^24) (hr : 0 ≤ 2*h*(h-1)+2*(n-h)*(23-(n-h))+a) :
    0 < h := by
  by_contra ht
  have e : h = 0 := by omega
  rw [e] at hr
  nlinarith

theorem neighbor (x y b : ℤ) (ht : b ≤ x+1+y) (hs : b ≤ x+1-y)
    (hy : y%2 = 1) : b ≤ x := by omega

theorem fourCycles (p h f k : ℤ) (hp : 0 < p) (hu : h ≤ 4*p)
    (hl : 3*p+4 < h) (hf : 0 ≤ f ∧ f ≤ 4) (ho : h = k*p+f) :
    h = 4*p := by
  by_cases hh : k ≤ 3
  · nlinarith
  have : 4 ≤ k := by omega
  nlinarith

theorem cyclic3452 (h f k : ℤ) (hh : 3452-89 ≤ h ∧ h ≤ 3452)
    (hf : 0 ≤ f ∧ f ≤ 4) (ho : h = k*863+f) : h = 3452 := by omega

theorem projection (m r w : ℤ) (hm : m%2 = 1) (hw : w%2 = 1)
    (hb : 4*m-r ≤ 4*w) (hu : r < 16) :
    m-2 ≤ w ∧ (r < 8 → m ≤ w) ∧ (r = 8 → w = m-2 → 4*m-r = 4*w) := by
  omega

theorem evenColumn (rows neg x : ℤ) (hr : 4 ∣ rows)
    (hx : rows - 2*neg = 4*x) : 2 ∣ neg := by omega

theorem volumeFactor (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 12) :
    4*12^(k-2)*(k+1)^(k-1) ≤ 3*11^(k-2)*k^k := by
  interval_cases k <;> norm_num

theorem twelve (p : ℤ) (hp : 818 ≤ p)
    (h : 4*(2^11*p)^2 ≤ 3*12^2*11^10) : False := by
  nlinarith

#print axioms midpoint
#print axioms flip
#print axioms layerCount
#print axioms roots
#print axioms firstRow
#print axioms neighbor
#print axioms fourCycles
#print axioms cyclic3452
#print axioms projection
#print axioms evenColumn
#print axioms volumeFactor
#print axioms twelve
end OddLayers
