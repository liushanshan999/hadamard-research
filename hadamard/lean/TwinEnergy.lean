import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace TwinEnergy

variable {G : Type} [AddCommGroup G] [Fintype G]

def shift (t : G) : G ≃ G where
  toFun x := t + x
  invFun x := x - t
  left_inv x := add_sub_cancel_left t x
  right_inv x := add_sub_cancel t x

def corr (u : G → ℤ) (d : G) := ∑ i, u i * u (i+d)
def conv (u z : G → ℤ) (s : G) := ∑ i, u i * z (s-i)
def energy (u : G → ℤ) := ∑ i, (u i)^2

theorem pairing (u z : G → ℤ) :
    energy (conv u z) = ∑ d, corr u d * corr z d := by
  calc
    _ = ∑ s, ∑ i, ∑ j, (u i*z (s-i)) * (u j*z (s-j)) := by
      simp only [energy, conv, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ s, ∑ j, (u i*z (s-i)) * (u j*z (s-j)) := Finset.sum_comm
    _ = ∑ i, ∑ d, u i * u (i+d) * corr z d := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, ← (shift i).sum_comp]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← (shift (i+d)).sum_comp, corr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [shift, Equiv.coe_fn_mk]
      rw [show i+d+s-i = s+d by abel, show i+d+s-(i+d) = s by abel]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [corr, Finset.sum_mul]

theorem split (u v : G → ℤ) (d : G) :
    corr (u+v) d + corr (u-v) d = 2 * (corr u d + corr v d) := by
  simp only [corr, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem splitBound [DecidableEq G] (a b u v z : G → ℤ) (q : ℤ)
    (hp : ∀ d, corr a d + corr b d + 2 * corr (u+v) d = if d = 0 then 2*q else 0)
    (hm : ∀ d, corr a d + corr b d + 2 * corr (u-v) d = if d = 0 then 2*q else 0) :
    energy (conv u z) ≤ q * energy z := by
  have h (d : G) : corr a d + corr b d + 2*corr u d + 2*corr v d =
      if d = 0 then 2*q else 0 := by
    linarith [hp d, hm d, split u v d]
  have e : energy (conv a z) + energy (conv b z) + 2*energy (conv u z) +
      2*energy (conv v z) = 2*q*energy z := by
    simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [← mul_assoc, ← add_mul, h]
    simp [ite_mul, corr, energy, sq, Finset.mul_sum, mul_assoc]
  have nn (w : G → ℤ) : 0 ≤ energy (conv w z) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [nn a, nn b, nn v]

theorem stripTooLarge (r p : ℤ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    2*r*p-r-1 < (r-1)*p^2 := by
  have h : 2*r ≤ (r-1)*p := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ p by omega)]

theorem ratioBound (r p : ℤ) (hp : 0 < p) (h : p^2 ≤ 2*r*p - 1) :
    p < 2*r := by
  by_contra! hn
  nlinarith

theorem fiveCycle (a b c d e : ℤ)
    (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) (hd : d^2 = 1) (he : e^2 = 1) :
    -5 ≤ (a*b+b*c+c*d+d*e+e*a) - 2*(a*c+b*d+c*e+d*a+e*b) := by
  have signs (x : ℤ) (h : x^2 = 1) : x = 1 ∨ x = -1 := by
    have h' : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h'|h' <;> omega
  rcases signs a ha with rfl|rfl <;> rcases signs b hb with rfl|rfl <;>
    rcases signs c hc with rfl|rfl <;> rcases signs d hd with rfl|rfl <;>
    rcases signs e he with rfl|rfl <;> decide

theorem order35 (a b c d : ℤ) (ha : -35 ≤ a-2*b) (hb : -35 ≤ c-2*d)
    (h1 : a+c+2*9 = 0) (h2 : b+d+2*(-15) = 0) : False := by omega

#print axioms pairing
#print axioms split
#print axioms splitBound
#print axioms stripTooLarge
#print axioms ratioBound
#print axioms fiveCycle
#print axioms order35
end TwinEnergy
