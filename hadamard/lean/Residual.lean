import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Residual

theorem oddSquare (z : ℤ) (hz : z ≡ 1 [ZMOD 2]) :
    z*z ≡ 1 [ZMOD 8] := by
  unfold Int.ModEq at *
  rw [Int.mul_emod]
  have hr : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  rcases hr with h|h|h|h <;> rw [h] <;> decide

theorem reducedSquare (d u n p s : ℤ) (hn : n ≡ 4 [ZMOD 8])
    (hs : s ≡ 0 [ZMOD 4])
    (h : n-4*p*s ≡ d*(2*u)^2 [ZMOD 32]) :
    n-4*p*s ≡ d*4 [ZMOD 32] := by
  have hps : p*s ≡ 0 [ZMOD 4] := by simpa using hs.mul_left p
  have hu : u ≡ 1 [ZMOD 2] := by
    have hh : n-4*(p*s) ≡ 4*(d*(u*u)) [ZMOD 32] := by
      convert h using 1 <;> ring
    have ho : d*(u*u) ≡ 1 [ZMOD 2] := by
      unfold Int.ModEq at *
      omega
    by_contra he
    have he' : u ≡ 0 [ZMOD 2] := by unfold Int.ModEq at *; omega
    have he'' : d*(u*u) ≡ 0 [ZMOD 2] := by
      simpa using (he'.mul_right u).mul_left d
    exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 2]) (ho.symm.trans he'')
  have hv : (2*u)^2 ≡ 4 [ZMOD 32] := by
    have hw := oddSquare u hu
    rw [show (2*u)^2 = 4*(u*u) by ring]
    unfold Int.ModEq at *
    omega
  exact h.trans (hv.mul_left d)

theorem noSingleSquare (d u v n p h s r : ℤ) (hn : n ≡ 4 [ZMOD 8])
    (hp : p ≡ 1 [ZMOD 2]) (hh : h ≡ 0 [ZMOD 2])
    (hs : s ≡ 0 [ZMOD 4]) (hr : r ≡ 0 [ZMOD 4])
    (he : 4*p*h+s+r=n)
    (h0 : n-4*p*s ≡ d*(2*u)^2 [ZMOD 32])
    (h1 : n-4*p*r ≡ d*(2*v)^2 [ZMOD 32]) : False := by
  have hx := reducedSquare d u n p s hn hs h0
  have hy := reducedSquare d v n p r hn hr h1
  have hpr : p*h ≡ 0 [ZMOD 2] := by simpa using hh.mul_left p
  have hd : p*(s-r) ≡ 0 [ZMOD 8] := by
    rw [mul_sub]
    rw [mul_assoc] at hx hy
    unfold Int.ModEq at *
    omega
  have heq : s-r ≡ 0 [ZMOD 8] := by
    have hw := hd.mul_left p
    rw [← mul_assoc, mul_zero] at hw
    simpa using (((oddSquare p hp).mul_right (s-r)).symm.trans hw)
  rw [mul_assoc] at he
  unfold Int.ModEq at *
  omega

-- The two possibilities for the last two Walsh directions after
-- cancellation of the U coefficient in a balanced pair of residuals.
theorem noBalancedPairEnd (p w n : ℤ) (hp : p ≡ 1 [ZMOD 2])
    (hw : w ≡ 1 [ZMOD 2]) (h0 : n ≡ 4+16*w [ZMOD 64])
    (h23 : n ≡ 4 [ZMOD 64] ∨
      (n ≡ 4*p [ZMOD 64] ∧ n ≡ 4*p^2 [ZMOD 64])) : False := by
  have h3 : n ≡ 4 [ZMOD 64] := by
    rcases h23 with h|⟨h,h'⟩
    · exact h
    have hh : p ≡ p*p [ZMOD 16] := by
      rw [sq] at h'
      unfold Int.ModEq at *
      omega
    have hp8 := oddSquare p hp
    have h16 : p ≡ 1 [ZMOD 16] := by
      unfold Int.ModEq at *
      have hrs : p%16 = 1 ∨ p%16 = 9 := by omega
      rw [Int.mul_emod] at hh
      rcases hrs with he|he <;> rw [he] at hh <;> omega
    unfold Int.ModEq at *
    omega
  unfold Int.ModEq at *
  omega

#print axioms oddSquare
#print axioms reducedSquare
#print axioms noSingleSquare
#print axioms noBalancedPairEnd
end Residual
