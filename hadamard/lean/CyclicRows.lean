import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace CyclicRows

theorem periodTest (m s : ℤ) (hm : 0 < m)
    (hl : -m < s) (hu : s < m) (hd : m ∣ s) : s = 0 := by
  obtain ⟨k,rfl⟩ := hd
  have : k = 0 := by
    by_contra hn
    rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with h|h <;> nlinarith
  simp [this]

theorem shortPeriods (m l h a b c d : ℤ)
    (hh : h = a+b+c+d)
    (ha : l*a ≤ m) (hb : l*b ≤ m) (hc : l*c ≤ m) (hd : l*d ≤ m) :
    l*h ≤ 4*m := by rw [hh]; linarith

theorem threeLayers (m l h : ℤ) (hm : 229 ≤ m) (hl : 3 ≤ l)
    (hh : 4*m-608 ≤ h) : 4*m < l*h := by nlinarith

theorem primeCase (m h : ℤ) (hm : 157 ≤ m)
    (hh : 4*m-608 ≤ h) : 4 < h := by omega

theorem fullRank (a b : ℤ)
    (hab : a+b = 4) (hle : a ≤ b) (h : 2 ≤ a) : a=2 ∧ b=2 := by omega

theorem fixedBound (w s : ℤ) (hw : 739591 ≤ w)
    (hs : s ≤ 259) (hu : w ≤ 863*s) : False := by omega

theorem firstOdd (n p : ℤ) (hn : 0 ≤ n) (hp : n < p) :
    ∀ k : ℤ, n ≤ (n + 2*k*p) ∨ (n + 2*k*p) ≤ -n := by
  intro k
  rcases (show 0 ≤ k ∨ k ≤ -1 by omega) with h1|h1
  · left
    nlinarith
  · right
    nlinarith

theorem average (p k : ℤ) (hp : 1 < p) (hk : 1 ≤ k ∧ k ≤ 4) :
    k*(p^2-1)+12*p^2-6*(p^2-1) ≤ 10*p^2+2 := by
  nlinarith [mul_nonneg (show 0 ≤ 4-k by omega) (show 0 ≤ p^2-1 by nlinarith)]

theorem oddThreshold (p : ℤ) (hp : 37 ≤ p) :
    10*p^2+2 < 12*p*(p-6) := by nlinarith

theorem triangle (p m x y z : ℤ) (hm : p < 2*m)
    (hx : m ≤ x) (hy : m ≤ y) (hz : x+y-p ≤ z) : 0 < z := by omega

theorem highDigit (p m z : ℤ) (hm : p < 2*m) (hl : 0 < z)
    (hu : z ≤ p) (hd : m ∣ z) : z = m := by
  obtain ⟨k,rfl⟩ := hd
  have : k = 1 := by
    by_contra hn
    rcases (show k ≤ 0 ∨ 2 ≤ k by omega) with h|h <;> nlinarith
  simp [this]

#print axioms periodTest
#print axioms shortPeriods
#print axioms threeLayers
#print axioms primeCase
#print axioms fullRank
#print axioms fixedBound
#print axioms firstOdd
#print axioms average
#print axioms oddThreshold
#print axioms triangle
#print axioms highDigit
end CyclicRows
