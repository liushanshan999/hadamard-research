import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FourRoots

theorem threeSquares {R : Type} [CommRing R] (x y z : R)
    (hxy : x*y = 0) (hxz : x*z = 0) (hyz : y*z = 0) :
    (x+y+z)^2 = x^2+y^2+z^2 := by
  calc
    _ = x^2+y^2+z^2 + 2*(x*y + x*z + y*z) := by ring
    _ = _ := by rw [hxy, hxz, hyz]; ring

theorem compressionGaps (p q : ℤ) :
    2*p^2*q-p*q-1-(p^2*(p-1)+p*(q-1)) = (p-1)*(2*p*q-p^2+1) ∧
    2*p^2*q-p^2-1-(p-1)*(p+q^2) = (q-1)*(2*p^2-(p-1)*(q+1)) := by
  constructor <;> ring

theorem compressionRange (p q : ℤ) (hp : 5 ≤ p) (hq : 5 ≤ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    (0 ≤ (p-1)*(2*p*q-p^2+1) ∧ 0 ≤ (q-1)*(2*p^2-(p-1)*(q+1))) ↔
      p < 2*q ∧ q < 2*p := by
  have hp0 : 0 < p-1 := by omega
  have hq0 : 0 < q-1 := by omega
  constructor
  · rintro ⟨h, k⟩
    constructor
    · by_contra! hbad
      have hgap : 2*q+1 ≤ p := by omega
      have ht : 2*p*q-p^2+1 < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ p by omega)]
      exact (not_lt.mpr h) (mul_neg_of_pos_of_neg hp0 ht)
    · by_contra! hbad
      have hgap : 2*p+3 ≤ q := by omega
      have ht : 2*p^2-(p-1)*(q+1) < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hgap hp0.le]
      exact (not_lt.mpr k) (mul_neg_of_pos_of_neg hq0 ht)
  · rintro ⟨h, k⟩
    constructor
    · apply mul_nonneg hp0.le
      nlinarith [mul_le_mul_of_nonneg_left h.le (show 0 ≤ p by omega)]
    · apply mul_nonneg hq0.le
      nlinarith [mul_le_mul_of_nonneg_left (show q+1 ≤ 2*p by omega) hp0.le]

-- A three-term convolution tests both transitions and coincidences.
theorem changes (p q d e : ℤ) (hq : 1 < q)
    (hgap : e ≤ 2*d+(p-1)*(q-1))
    (htest : q^2*(3*(p^2-p+1)*(q-1) +
       4*((p^2-2*p+2)*(q-1)-2*d) + 2*((p^2-2*p+2)*(q-1)-2*e)) ≤
       (2*p^2*q-1)*(3*q*(q-1))) :
    (3*p^2-19*p+19)*(q-1) < 16*d := by
  have hq0 : 0 < q := by omega
  have hq2 := mul_pos hq0 hq0
  by_contra! h
  have hu := mul_le_mul_of_nonneg_left hgap hq2.le
  have hd := mul_le_mul_of_nonneg_left h hq2.le
  have hv := mul_pos hq0 (show 0 < q-1 by omega)
  linarith

theorem repeatedBlocks (p q d : ℤ) (hp : 13 ≤ p) (hq : 1 < q)
    (h : (3*p^2-19*p+19)*(q-1) < 16*d) (hd : d ≤ (p+2)*(q-1)) : False := by
  have he : 16*(p+2) ≤ 3*p^2-19*p+19 := by nlinarith [sq_nonneg (p-13)]
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ q-1 by omega)]

theorem residualPrimes (p q : ℤ) (hp : 3 ≤ p) (hgap : p+2 ≤ q)
    (h : p^2 < 2*q) (k : q < 2*p) : p = 3 ∧ q = 5 := by
  have small : p < 4 := by
    by_contra! hlarge
    nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ p-4 by omega)]
  omega

theorem sixPoints (a b c : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    2*a + 2*b + 2*c ≠ 0 := by omega

#print axioms threeSquares
#print axioms compressionGaps
#print axioms compressionRange
#print axioms changes
#print axioms repeatedBlocks
#print axioms residualPrimes
#print axioms sixPoints
end FourRoots
