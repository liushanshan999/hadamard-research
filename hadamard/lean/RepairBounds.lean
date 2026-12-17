import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace RepairBounds

-- The two estimates come from Parseval before and after using integrality.
theorem oneCoefficient {p a e : ℤ} (ha : 0 ≤ a) (he : 0 < e)
    (hsize : (a+2)^2 ≤ p)
    (hcs : (p-a-a^2)*e ≤ p-a)
    (hdiscrete : p*(e-1) ≤ (a+1)*e^2-a) : e = 1 := by
  by_contra h
  have he' : 2 ≤ e := by omega
  have hp : 0 < p := by nlinarith
  have he2 : p ≤ 2*(a+1)*e := by
    apply le_of_mul_le_mul_right _ he
    linarith only [ha,hdiscrete,mul_le_mul_of_nonneg_left he' hp.le]
  have hw : 2*(a+1) < p-a-a^2 := by nlinarith
  linarith only [ha,he2,hcs,mul_lt_mul_of_pos_right hw he]

-- The number b of columns outside the good blocks satisfies
-- b/n <= 1/(2*p) + k*p/(p-2)^2.
theorem columnBudget {p k n b : ℤ} (hp : 12 ≤ p) (hn : 0 < n) (hk : 0 ≤ k)
    (hsize : (k+2)^2 ≤ p)
    (hb : 2*p*(p-2)^2*b ≤ n*((p-2)^2 + 2*k*p^2)) :
    p*b ≤ (k+2)*n := by
  have hs : 6*k ≤ p := by nlinarith [sq_nonneg (k-1)]
  have ht : p^3 ≤ (p+6)*(p-2)^2 := by nlinarith
  have hu : k*p^2 ≤ (k+1)*(p-2)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < p by omega)
    linarith only [mul_le_mul_of_nonneg_left ht hk,
      mul_le_mul_of_nonneg_right hs (sq_nonneg (p-2))]
  have hv : 0 < (p-2)^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*(p-2)^2 by omega)
  linarith only [hb, mul_le_mul_of_nonneg_right hu hn.le, mul_pos hn hv]

theorem independenceMargins {p k n b : ℤ} (hp : 0 < p) (hn : 0 < n)
    (hk : 0 ≤ k) (hsize : (k+2)^2 ≤ p) (hb : p*b ≤ (k+2)*n) :
    (k+1)*b < n ∧ k*b*p+k*n < n*p := by
  have h1 : (k+1)*(k+2) < p := by nlinarith
  have h2 : k*(k+2)+k < p := by nlinarith
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ k+1 by omega),
      mul_lt_mul_of_pos_right h1 hn]
  · linarith only [mul_le_mul_of_nonneg_left hb hk, mul_lt_mul_of_pos_right h2 hn]

#print axioms oneCoefficient
#print axioms columnBudget
#print axioms independenceMargins
end RepairBounds
