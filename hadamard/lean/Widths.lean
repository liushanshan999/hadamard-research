import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

set_option autoImplicit false
namespace Widths

def Window (n t s : ℤ) : Prop :=
  4*t^2*(t+2)*s ≤ 4*t^2*n+(t+2)*n

variable {n t s u h : ℤ}

theorem upper (hn : 0 < n) (ht : 4 ≤ t) (hs : Window n t s) :
    8*(t+2)*s ≤ 9*n := by
  unfold Window at hs
  have hp : 0 < t^2 := by nlinarith
  apply le_of_mul_le_mul_left _ hp
  have hw : 2*(t+2) ≤ t^2 := by nlinarith
  linarith only [hs, mul_le_mul_of_nonneg_right hw hn.le]

theorem lower (hn : 0 < n) (ht : 4 ≤ t) (hs : Window n t s) :
    13*n ≤ 8*(t+2)*(n-t*s) := by
  unfold Window at hs
  apply le_of_mul_le_mul_left _ (show 0 < t by omega)
  linarith only [hs, mul_le_mul_of_nonneg_right ht hn.le]

theorem height (hn : 0 < n) (ht : 4 ≤ t) (hs : Window n t s)
    (hu : Window n t u) (he : t*h = n-s-u) :
    15*n ≤ 16*(t+2)*h := by
  apply le_of_mul_le_mul_left _ (show 0 < t by omega)
  linarith only [upper hn ht hs, upper hn ht hu,
    congrArg (fun x : ℤ => (t+2)*x) he, mul_le_mul_of_nonneg_right ht hn.le]

theorem energyGap (hn : 0 < n) (ht : 4 ≤ t) (hp : 0 < s)
    (hs : Window n t s) (hu : Window n t u) (he : t*h = n-s-u) :
    s^2 < (n-t*s)*h := by
  have hh := height hn ht hs hu he
  have hl := lower hn ht hs
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 15*n by omega)
  have h2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*(t+2)*(n-t*s) by omega)
  have hw := upper hn ht hs
  have h3 := mul_self_le_mul_self (show 0 ≤ 8*(t+2)*s by
    exact mul_nonneg (by omega) hp.le) hw
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 128*(t+2)^2 by nlinarith)
  have hn2 : 0 < n^2 := by nlinarith
  linarith only [h1,h2,h3,hn2]

theorem oddGram {P a : ℤ} (ht : t = 4*P) (hn : n ≡ 4 [ZMOD 8])
    (hs : s ≡ 0 [ZMOD 4]) (he : 4*a = n-t*s) :
    a ≡ 1 [ZMOD 2] := by
  have hps : P*s ≡ 0 [ZMOD 4] := by simpa using hs.mul_left P
  rw [ht, mul_assoc] at he
  unfold Int.ModEq at *
  omega

#print axioms upper
#print axioms lower
#print axioms height
#print axioms energyGap
#print axioms oddGram

end Widths
