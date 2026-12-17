import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ReflectionPair

-- The changes by even elements encode the carries of the binary xor.
theorem liftSquares {R : Type} [CommRing R] (h m z : R) :
    h^2 + (m+h-2*z)^2 - m^2 =
      2*(h^2 + m*h) + 4*(z^2-z*(m+h)) := by
  ring

theorem weightCarry (h z : ℤ) (hh : 2 ∣ h) (hz : 2 ∣ z) :
    4 ∣ 2*h-2*z := by
  omega

variable {K : Type} [CommRing K] [IsDomain K]

-- Write the coefficient with a minus sign; in characteristic two it is plus.
theorem twoRoots {x y m b : K} (hx : x^2-m*x = b) :
    y^2-m*y = b ↔ y = x ∨ y = m-x := by
  rw [← hx, ← sub_eq_zero, show y^2-m*y-(x^2-m*x) = (y-x)*(y-(m-x)) by ring]
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem zeroBranch {x y : K} (h2 : (2 : K) = 0) (hy : y^2 = x^2) : y = x := by
  apply sub_eq_zero.mp
  have h : (y-x)*(y-x) = 0 := by
    calc
      _ = (y^2 - x^2) + 2*(x^2-y*x) := by ring
      _ = 0 := by rw [hy, h2]; ring
  exact (mul_eq_zero.mp h).elim id id

theorem fixedTwice (f : K →+* K) (x m b : K)
    (hm : f m = m) (hb : f b = b) (hx : x^2-m*x = b) : f (f x) = x := by
  have hf := congrArg f hx
  rw [map_sub, map_pow, map_mul, hm, hb] at hf
  rcases (twoRoots hx).mp hf with h | h
  · rw [h, h]
  · rw [h, map_sub, hm, h, sub_sub_cancel]

-- u counts the unit classes after compression by a factor q.
theorem compressionGap (n q u rest : ℤ) (hn : 0 < n) (hq : 3 ≤ q)
    (hu : q^2*u = (q-1)*n) (hr : 0 < rest)
    (he : 2*u*q^2 + rest = 4*n) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hn.le]

theorem traceGap (n k : ℤ) (hn : 5 ≤ n)
    (he : (n-2)*k^2 = 2*(n-1)) : False := by
  have h : (n-2)*(k^2-2) = 2 := by linarith
  have hl : k^2-2 ≥ 1 := by
    by_contra! hc
    have hz : k^2-2 ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n-2 by omega) hz]
  nlinarith [mul_nonneg (show 0 ≤ n-2 by omega) (sub_nonneg.mpr hl)]

theorem squareModNine (x : ℤ) :
    x^2 % 9 = 0 ∨ x^2 % 9 = 1 ∨ x^2 % 9 = 4 ∨ x^2 % 9 = 7 := by
  have h : x^2 % 9 = (x%9)^2 % 9 := by
    rw [sq, sq, ← Int.mul_emod]
  rw [h]
  have lo : 0 ≤ x % 9 := by omega
  have hi : x % 9 ≤ 8 := by omega
  interval_cases x % 9 <;> decide

theorem noTwoSquares (x y : ℤ) : x^2 + y^2 ≠ 1725 := by
  have hx := squareModNine x
  have hy := squareModNine y
  omega

#print axioms liftSquares
#print axioms weightCarry
#print axioms twoRoots
#print axioms zeroBranch
#print axioms fixedTwice
#print axioms compressionGap
#print axioms traceGap
#print axioms squareModNine
#print axioms noTwoSquares
end ReflectionPair
