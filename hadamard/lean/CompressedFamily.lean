import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace CompressedFamily

-- At x=0 all the high mixed layers have strictly positive weights.
theorem signLock (s : Finset ℕ) (w e : ℕ → ℤ)
    (hw : ∀ i ∈ s, 0 < w i) (he : ∀ i ∈ s, e i = 1 ∨ e i = -1)
    (h : ∑ i ∈ s, w i * e i = ∑ i ∈ s, w i) :
    ∀ i ∈ s, e i = 1 := by
  intro i hi
  rcases he i hi with h1 | h1
  · exact h1
  · have hlt : ∑ j ∈ s, w j * e j < ∑ j ∈ s, w j := by
      apply Finset.sum_lt_sum
      · intro j hj
        rcases he j hj with h2 | h2 <;> rw [h2] <;> linarith [hw j hj]
      · exact ⟨i, hi, by rw [h1]; linarith [hw i hi]⟩
    exact False.elim (ne_of_lt hlt h)

theorem pureLock (q a b z : ℤ) (hq : 3 ≤ q)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hz : a-b = q*z) :
    a = b := by
  rcases lt_trichotomy z 0 with h | h | h
  · have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ q by omega)
    linarith [show -2 ≤ a-b by omega]
  · rw [h, mul_zero] at hz
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ q by omega)
    linarith [show a-b ≤ 2 by omega]

theorem properCompression (n d e b : ℤ) (hn : 5 ≤ n)
    (hd : 5*d ≤ n) (he : e ≤ n) (hb : 5*b ≤ n) :
    e+b ≤ 2*n-d-1 := by
  omega

theorem lastPure (p X q : ℤ) (hp : 5 ≤ p) (hx : p ≤ X)
    (hlo : X < q) (hhi : q < 2*X) :
    p*X-p+(p-1)*q^2 ≤ 2*(p*X*q)-p*X-1 := by
  have h1 := mul_nonneg (show 0 ≤ (p-1)*q by
    exact mul_nonneg (by omega) (by omega)) (show 0 ≤ 2*X-q by omega)
  linarith [mul_nonneg (show 0 ≤ X by omega) (show 0 ≤ q-p by omega)]

-- B=p^(2h); p^a <= p*B. The analytic estimate 5*T>3*q is an input.
theorem peakExclusion (p q B T n : ℝ) (hb : 0 < B) (hq : 0 < q)
    (hsize : 50*p < 9*q) (ht : 3*q < 5*T)
    (hn : n ≤ p*B*q) : 2*n-1 < B*T^2 := by
  have h1 : 9*q^2 < 25*T^2 := by nlinarith
  have h2 := mul_lt_mul_of_pos_right hsize hq
  have h3 : 2*p*q < T^2 := by linarith
  linarith [mul_lt_mul_of_pos_left h3 hb]

#print axioms signLock
#print axioms pureLock
#print axioms properCompression
#print axioms lastPure
#print axioms peakExclusion
end CompressedFamily
