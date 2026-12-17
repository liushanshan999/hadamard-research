import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace PrefixBound

theorem minorant (u v w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    2*w*(u^2-v^2) - w^2*(u^2+v^2) ≤ 2*(max (u-v) 0)^2 := by
  rcases le_total u v with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have h1 : u^2-v^2 ≤ 0 := by nlinarith
    have h2 := mul_nonpos_of_nonneg_of_nonpos hw h1
    have h3 := mul_nonneg (sq_nonneg w) (add_nonneg (sq_nonneg u) (sq_nonneg v))
    linarith
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [sq_nonneg (u-v-w*u), sq_nonneg (u-v-w*v)]

theorem totalBudget (g n r a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : n-65 ≤ g) (ht : t ≤ (r+1)*n) :
    (n-65)*a - (r+1)*n*b ≤ g*a - t*b := by
  linarith [mul_le_mul_of_nonneg_right hg ha, mul_le_mul_of_nonneg_right ht hb]

theorem zeroFibre (q : ℤ) :
    (2*q-1) - (q-1) = q ∧ (2*q-1) + (q-1)*(q-1) = q^2 := by
  constructor <;> ring

theorem normalizedOverlap (n u v t : ℤ) (hn : n % 2 = 1) (hu : u % 2 = 0) :
    (4*n-4*u+4*v - 4*n*t) % 8 = 0 ↔ (v-(1-t)) % 2 = 0 := by
  have hprod : (n*t) % 2 = t % 2 := by
    rw [Int.mul_emod, hn, one_mul, Int.emod_emod]
  rw [mul_assoc (4 : ℤ) n t]
  omega

-- A nonconstant coefficient can occur only if its support precedes i.
theorem sparseAverage (p c t : ℝ) (hp : p ≤ 1/2) (ht : 0 ≤ t)
    (h : c^2 ≤ p*t) : 2*c^2 ≤ t := by
  linarith [mul_le_mul_of_nonneg_right hp ht]

-- x=A/m, y=B/m. The scale a satisfies (1-x)*a=d-x.
theorem scaledBudget (x y s d a : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (ha : (1-x)*a = d-x)
    (hb : x*(1-a)^2-y ≤ s+d^2/2-2*a*d+a^2) :
    x ≤ (1+x)*(s+y) := by
  have h₁ : x-y ≤ s+d^2/2-(1-x)*a^2 := by
    linarith [congrArg (fun t : ℝ => t*a) ha]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*(1+x) by linarith)
  have h₃ := mul_nonneg (show 0 ≤ 1-x by linarith) (sq_nonneg (a*(1+x)-x))
  have hd : d = x+(1-x)*a := by linarith
  rw [hd] at h₂
  linarith

theorem walshBudget (v w s d t : ℝ)
    (heven : 3*v ≤ s-d^2) (hodd : 2*t+4*w ≤ s) :
    v+w+t/2+d^2/3 ≤ 7*s/12 := by
  linarith

theorem linearGain (a r l c : ℝ) (hc : (r-a)*c = r*l) :
    (r-a)*(a*c^2-r*(c-l)^2) = r*a*l^2 := by
  linarith [congrArg (fun t : ℝ => t^2) hc,
    congrArg (fun t : ℝ => t*(r-a)*c) hc]

-- A and B are the first two weights. C*(1/A+1/B+3)=1.
theorem threeWeights (A B C d z : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hc : C*(B+A+3*A*B) = A*B) :
    C ≤ A*(1-d+z)^2+B*z^2+d^2/3 := by
  have pos := mul_pos ha hb
  apply le_of_mul_le_mul_left _ pos
  have h1 := mul_nonneg hb.le (sq_nonneg (A*(1-d+z)-C))
  have h2 := mul_nonneg ha.le (sq_nonneg (B*z+C))
  have h3 := mul_nonneg pos.le (sq_nonneg (d-3*C))
  linarith [congrArg (fun t : ℝ => t*C) hc]

theorem entropyCorrection (m s v L : ℝ) (hm : 0 < m) (hv : 0 ≤ v)
    (hs : 2*v ≤ m*s) (h : m*(s/2+s^2/12) ≤ L) : 3*m*v+v^2 ≤ 3*m*L := by
  have ht : 0 ≤ m*s-2*v := by linarith
  have hu := mul_nonneg ht (show 0 ≤ m*s+2*v by linarith)
  linarith [mul_nonneg hm.le ht, mul_le_mul_of_nonneg_left h hm.le]

#print axioms minorant
#print axioms totalBudget
#print axioms zeroFibre
#print axioms normalizedOverlap
#print axioms sparseAverage
#print axioms scaledBudget
#print axioms walshBudget
#print axioms linearGain
#print axioms threeWeights
#print axioms entropyCorrection
end PrefixBound
