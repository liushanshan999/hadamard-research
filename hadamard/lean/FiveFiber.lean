import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FiveFiber

theorem threeExceptions (m a b c z : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : z+a+b+c = 4*m)
    (e : 16*z+36*a+196*b+256*c = 64*m+60) :
    a = 3 ∧ b = 0 ∧ c = 0 := by omega

theorem centerCount (m d : ℤ) (hs : 16*m+4*d+3 = 16*m-1) :
    d = -1 := by omega

theorem skewPair (s r q : ℤ) (hs : -6 ≤ s ∧ s ≤ 6)
    (he : 16*r+2*s=16*q) : s = 0 := by omega

theorem noInvolution (x y z : ℤ) (a : x%2=1) (b : y%2=1) (c : z%2=1) :
    2*(x+y+z) ≠ 0 := by omega

theorem scalarLimit (a b c : ℤ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

def energy (a b c d : ℤ) : ℤ := a^2+b^2+c^2+d^2

theorem fourLimit (a b c d e f g h i j k l : ℤ) :
    energy (-(a+e+i)) (-(b+f+j)) (-(c+g+k)) (-(d+h+l)) ≤
      3*(energy a b c d+energy e f g h+energy i j k l) := by
  unfold energy
  simp only [neg_sq]
  linarith [scalarLimit a e i, scalarLimit b f j, scalarLimit c g k, scalarLimit d h l]

theorem widthLimit (q k x y z w : ℤ)
    (hx : 4*x+15=q*k+q-1) (hy : 4*y=q) (hz : 4*z=q) (hw : 4*w=q)
    (hu : x ≤ 3*(y+z+w)) : q*k ≤ 8*q+16 := by omega

theorem cycleLimit (a b c d : ℤ)
    (ha : -26 ≤ a ∧ a ≤ 26) (hb : -26 ≤ b ∧ b ≤ 26)
    (hc : -26 ≤ c ∧ c ≤ 26) (hd : -26 ≤ d ∧ d ≤ 26) :
    energy a b c d < 3452 := by
  unfold energy
  nlinarith

theorem twoFive (k : ℤ) (hk : 0 ≤ k) :
    4*43*(9+1+9+1)+k ≠ 3440-4*12 := by omega

#print axioms threeExceptions
#print axioms centerCount
#print axioms skewPair
#print axioms noInvolution
#print axioms scalarLimit
#print axioms fourLimit
#print axioms widthLimit
#print axioms cycleLimit
#print axioms twoFive
end FiveFiber
