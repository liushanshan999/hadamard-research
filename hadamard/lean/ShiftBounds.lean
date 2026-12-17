import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Matrix
open scoped Kronecker
namespace ShiftBounds

variable {I : Type} [Fintype I]

theorem symNormalize (T A : Matrix I I ℝ) (h : T * Aᵀ = A * Tᵀ) :
    (A * Tᵀ)ᵀ = A * Tᵀ := by
  rw [transpose_mul, transpose_transpose, h]

theorem overlay {J : Type} [Fintype J] (U V : Matrix I I ℤ) (A B : Matrix J J ℤ)
    (hu : U * Vᵀ = V * Uᵀ) (ha : A * Bᵀ = -(B * Aᵀ)) :
    (U ⊗ₖ A) * (V ⊗ₖ B)ᵀ = -((V ⊗ₖ B) * (U ⊗ₖ A)ᵀ) := by
  change (U ⊗ₖ A) * (Vᵀ ⊗ₖ Bᵀ) = -((V ⊗ₖ B) * (Uᵀ ⊗ₖ Aᵀ))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hu, ha]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply, neg_apply, mul_neg]

variable [DecidableEq I]

theorem antiNormalize (T A B : Matrix I I ℝ) (ht : Tᵀ * T = 1)
    (ha : T * Aᵀ = A * Tᵀ) (hb : T * Bᵀ = B * Tᵀ)
    (hab : A * Bᵀ = -(B * Aᵀ)) :
    A * Tᵀ * (B * Tᵀ) = -(B * Tᵀ * (A * Tᵀ)) := by
  have cancel (X Y : Matrix I I ℝ) (hy : T * Yᵀ = Y * Tᵀ) :
      X * Tᵀ * (Y * Tᵀ) = X * Yᵀ := by
    calc
      _ = X * Tᵀ * (T * Yᵀ) := by rw [hy]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc X Tᵀ T, ht, Matrix.mul_one]
  rw [cancel A B hb, cancel B A ha, hab]

theorem involution (T A : Matrix I I ℝ) (ht : Tᵀ * T = 1)
    (ha : T * Aᵀ = A * Tᵀ) (haa : A * Aᵀ = 1) :
    A * Tᵀ * (A * Tᵀ) = 1 := by
  calc
    _ = A * Tᵀ * (T * Aᵀ) := by rw [ha]
    _ = 1 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc A Tᵀ T, ht, Matrix.mul_one, haa]

theorem traceZero (C V : Matrix I I ℝ) (hc : C * C = 1)
    (hv : C * V = -(V * C)) : V.trace = 0 := by
  have h : (C * V * C).trace = V.trace := by
    rw [trace_mul_cycle, hc, Matrix.one_mul]
  rw [hv, Matrix.neg_mul, Matrix.mul_assoc, hc, Matrix.mul_one, trace_neg] at h
  linarith

-- A single odd row forces an extra word when counting incident cells.
theorem localCost (big singles odd cost : ℕ)
    (he : cost = 2*big+singles+odd) (hodd : 1 ≤ singles+odd)
    (h : 4*cost < 28) : big ≤ 2 ∧ (big = 2 → singles ≤ 2) := by
  omega

-- A sender and receiver joined by one large entry cannot cover the cut gap.
theorem cutGap (u y x Y r a b c d : ℤ)
    (hs : u-y = r+a-b) (ht : Y-x = r+c-d)
    (ha : 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 2) (hb : 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 2) :
    -4 ≤ (u-y)-(Y-x) ∧ (u-y)-(Y-x) ≤ 4 := by
  omega

theorem smallDimension (k slots : ℕ) (hk : k ≤ 13)
    (hs : 28 ≤ slots) (hd : slots ≤ 2*k) : False := by omega

#print axioms symNormalize
#print axioms overlay
#print axioms antiNormalize
#print axioms involution
#print axioms traceZero
#print axioms localCost
#print axioms cutGap
#print axioms smallDimension
end ShiftBounds
