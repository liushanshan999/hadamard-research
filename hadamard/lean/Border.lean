import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
namespace Border

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem projection (T : Matrix I I ℚ) (L : Matrix I J ℚ) (m : ℚ)
    (hl : Lᵀ*L = (4*m) • (1 : Matrix J J ℚ))
    (ht : T*Tᵀ = (16*m+12) • (1 : Matrix I I ℚ) - (4:ℚ) • (L*Lᵀ)) :
    T*(Tᵀ*L) = (12:ℚ) • L := by
  rw [← Matrix.mul_assoc, ht, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_assoc, hl, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, ← sub_smul]
  congr 1
  ring

theorem tightFrame (T : Matrix I I ℚ) (L : Matrix I J ℚ) (m : ℚ)
    (hl : Lᵀ*L = (4*m) • (1 : Matrix J J ℚ))
    (ht : T*Tᵀ = (16*m+12) • (1 : Matrix I I ℚ) - (4:ℚ) • (L*Lᵀ)) :
    (Tᵀ*L)ᵀ*(Tᵀ*L) = (48*m) • (1 : Matrix J J ℚ) := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, projection T L m hl ht,
    Matrix.mul_smul, hl, smul_smul]
  congr 1
  ring

theorem columnGram (T : Matrix I I ℚ) (L : Matrix I J ℚ) (m : ℚ) (hm : 0 < m)
    (hl : Lᵀ*L = (4*m) • (1 : Matrix J J ℚ))
    (ht : T*Tᵀ = (16*m+12) • (1 : Matrix I I ℚ) - (4:ℚ) • (L*Lᵀ)) :
    Tᵀ*T + (1/3:ℚ) • ((Tᵀ*L)*(Tᵀ*L)ᵀ) = (16*m+12) • (1 : Matrix I I ℚ) := by
  have hn : 16*m+12 ≠ 0 := by linarith
  have h : T*((16*m+12)⁻¹ • (Tᵀ + (1/3:ℚ) • ((Tᵀ*L)*Lᵀ))) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc T (Tᵀ*L),
      projection T L m hl ht, Matrix.smul_mul, smul_smul, ht,
      show (1/3:ℚ)*12 = 4 by norm_num, sub_add_cancel, inv_smul_smul₀ hn]
  have h' := congrArg (fun A : Matrix I I ℚ => (16*m+12) • A)
    (Matrix.mul_eq_one_comm.mp h)
  dsimp only at h'
  rw [Matrix.smul_mul, smul_inv_smul₀ hn, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_assoc (Tᵀ*L) Lᵀ T] at h'
  rw [transpose_mul, transpose_transpose]
  exact h'

theorem parityBudget (a b c d : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (he : 4 ∣ 9-3*(a+b+c+d)) : a+b+c+d = 3 := by
  omega

theorem disjoint (intersection : ℤ) (h : 0 ≤ intersection) (hu : intersection < 3)
    (hd : 3 ∣ 9-2*(6-2*intersection)) : intersection = 0 := by
  omega

theorem rayBound (m n e : ℤ) (he : 0 ≤ e)
    (ht : 81*n+9*(4*m-n)+e = 108*m) : n ≤ m ∧ (n=m → e=0) := by
  omega

theorem saturation (m a b c d : ℤ)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (h : a+b+c+d = 4*m) : a=m ∧ b=m ∧ c=m ∧ d=m := by
  omega

theorem transversal (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c=3) (h1 : 2 ∣ 3-a) (h2 : 2 ∣ 3-b) (h3 : 2 ∣ 3-c) :
    a=1 ∧ b=1 ∧ c=1 := by
  omega

omit [DecidableEq I] [DecidableEq J] in
theorem borderCross (T : Matrix I I ℚ) (L R : Matrix I J ℚ)
    (C D W K : Matrix J J ℚ)
    (ha : Tᵀ*L = (2:ℚ) • (R*Wᵀ))
    (hk : C*K = -((2:ℚ) • (Wᵀ*D))) :
    Tᵀ*(L*D)+(R*C)*K = 0 := by
  rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc R C, hk, Matrix.mul_neg, Matrix.mul_smul, add_neg_cancel]

theorem assembled (T : Matrix I I ℚ) (F E : Matrix I J ℚ) (K : Matrix J J ℚ) (n : ℚ)
    (h1 : Tᵀ*T+E*Eᵀ = n • (1 : Matrix I I ℚ)) (h2 : Tᵀ*F+E*K = 0)
    (h3 : Fᵀ*F+Kᵀ*K = n • (1 : Matrix J J ℚ)) :
    (fromBlocks T F Eᵀ K)ᵀ * (fromBlocks T F Eᵀ K) = n • 1 := by
  have h4 := congrArg Matrix.transpose h2
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_zero] at h4
  rw [fromBlocks_transpose, fromBlocks_multiply, transpose_transpose, h1, h2, h3, h4]
  rw [← fromBlocks_one (l := I) (m := J), fromBlocks_smul, smul_zero, smul_zero]

#print axioms projection
#print axioms tightFrame
#print axioms columnGram
#print axioms parityBudget
#print axioms disjoint
#print axioms rayBound
#print axioms saturation
#print axioms transversal
#print axioms borderCross
#print axioms assembled
end Border
