import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ShadowDistance

theorem cosets (p d m u v : ℤ) (hp : 12*d < p) (hm : p-d ≤ m)
    (hu : u ≤ v) (huv : 2*m ≤ 2*u + 2*v) (hd : 0 ≤ d) :
    2*p < 6*m ∧ 2*p < 6*v := by omega

theorem momentDegree (p m : ℤ) :
    4*m - (6*m - 2*p) = 2*(p-m) := by ring

theorem shellPoint (m j h : ℤ) (he : j = 2*m-h) :
    j*(4*m-j) = (2*m)^2-h^2 := by rw [he]; ring

theorem rankLayer (j t : ℤ) (ht : t < j) (ha : 0 ≤ t)
    (hb : t ≠ j-1) : 0 ≤ t ∧ t ≤ j-2 := by omega

theorem positiveInner (m t : ℤ) (h : m ≤ m+2*t) : 0 ≤ t := by omega

theorem matchDegree (j k v : ℤ) (h : 0 ≤ j-k) (hk : v ≤ 3*k) :
    v ≤ 3*j := by omega

theorem traceCap (j r m : ℤ) (hj : 0 < j) (hm : 0 < m)
    (h : (j*m)^2 ≤ r * (m*j^2 + 3*j*m)) :
    j*m ≤ (j+3)*r := by
  have hv := mul_pos hj hm
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [h]

theorem topTerms (N d a b : ℤ)
    (h : 24*b + 6*d*N^2*a =
      N*((N+1)*(N+2)-(N-2*d+1)*(N-2*d+2))*a) :
    12*b + d*N*(N+2*d-3)*a = 0 := by linarith

theorem nodeGap (N j k : ℤ) (hj : j < k) (hk : 2*k ≤ N) :
    j*(N-j) < k*(N-k) := by
  have := mul_pos (show 0 < k-j by omega) (show 0 < N-j-k by omega)
  nlinarith

theorem nodeRatio (N M i j : ℤ) (hn : N ≤ M) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    j*(M-j)*(N-i-j) ≤ j*(N-j)*(M-i-j) := by
  have := mul_nonneg (mul_nonneg hi hj) (sub_nonneg.mpr hn)
  linarith

theorem rankRatio (N M i d : ℤ) (hn : N ≤ M) (hi : 0 ≤ i) (hd : 0 ≤ d) :
    (M+4*d+i)*(N-i) ≤ (N+4*d+i)*(M-i) := by
  have := mul_nonneg (show 0 ≤ 4*d+2*i by omega) (sub_nonneg.mpr hn)
  linarith

theorem correctedBasis (x A s : ℤ) :
    x^2-A*x = x*(x-s) - (A-s)*x := by ring

theorem threshold (p : ℤ) (hp : 853 ≤ p) :
    12*38*p < p^2-1 ∧ 3200 ≤ 4*(p-38) := by
  constructor <;> nlinarith

theorem target : 863*(863-38) = (711975 : ℤ) := by decide

#print axioms cosets
#print axioms momentDegree
#print axioms shellPoint
#print axioms rankLayer
#print axioms positiveInner
#print axioms matchDegree
#print axioms traceCap
#print axioms topTerms
#print axioms nodeGap
#print axioms nodeRatio
#print axioms rankRatio
#print axioms correctedBasis
#print axioms threshold
#print axioms target
end ShadowDistance
