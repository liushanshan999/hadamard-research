import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
namespace Tail

variable {I : Type} [Fintype I]

def mass (A : Matrix I I ℝ) := (Aᵀ * A).trace

theorem entries (A : Matrix I I ℝ) : mass A = ∑ i, ∑ j, A j i ^ 2 := by
  simp only [mass, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

theorem positive (A : Matrix I I ℝ) : 0 ≤ mass A := by
  rw [entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem flipped (A : Matrix I I ℝ) : mass Aᵀ = mass A := by
  unfold mass
  rw [transpose_transpose, trace_mul_comm]

theorem double (A : Matrix I I ℝ) : mass (A+A) = 4*mass A := by
  simp only [mass, transpose_add, add_mul, mul_add, trace_add]
  ring

theorem parallelogram (A B : Matrix I I ℝ) :
    mass (A+B) + mass (A-B) = 2*(mass A + mass B) := by
  simp only [mass, transpose_add, transpose_sub, add_mul, mul_add, sub_mul,
    mul_sub, trace_add, trace_sub]
  ring

theorem squareGap (A B : Matrix I I ℝ) (r : ℝ) :
    0 ≤ r*(r+1)*mass (A+B) + (r+1)*mass A - r*mass B := by
  have h := positive (r • (A+B) + A)
  simp only [mass, transpose_add, transpose_smul, add_mul, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul] at h ⊢
  linarith only [h]

variable [DecidableEq I]

theorem scaleLeft (S A : Matrix I I ℝ) (t : ℝ) (hs : Sᵀ*S = t • (1 : Matrix I I ℝ)) :
    mass (S*A) = t*mass A := by
  unfold mass
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ S, hs, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem tileBound (c A : Matrix I I ℝ) (m : ℝ)
    (hc : cᵀ*c = (m-1) • (1 : Matrix I I ℝ)) (hs : cᵀ = -c) :
    mass (c*Aᵀ + A*c) ≤ 4*(m-1)*mass A := by
  have he : mass (A*c) = (m-1)*mass A := by
    rw [← flipped (A*c), transpose_mul, hs, Matrix.neg_mul]
    have hn (U : Matrix I I ℝ) : mass (-U) = mass U := by
      simp only [mass, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hn, scaleLeft c Aᵀ (m-1) hc, flipped]
  have h := parallelogram (c*Aᵀ) (A*c)
  rw [he, scaleLeft c Aᵀ (m-1) hc, flipped] at h
  linarith only [h, positive (c*Aᵀ - A*c)]

-- The upper left block of (C+E)H^T + H(C+E).
theorem triangular (c w A B : Matrix I I ℝ) (m : ℝ)
    (hc : cᵀ*c = (m-1) • (1 : Matrix I I ℝ)) (hs : cᵀ = -c)
    (hw : wᵀ*w = m • (1 : Matrix I I ℝ))
    (he : c*Aᵀ + A*c + (w*Bᵀ + w*Bᵀ) = 0) :
    m*mass B ≤ (m-1)*mass A := by
  have eq := eq_neg_of_add_eq_zero_left he
  have h := tileBound c A m hc hs
  have hn (U : Matrix I I ℝ) : mass (-U) = mass U := by
    simp only [mass, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [eq, hn, double, scaleLeft w Bᵀ m hw, flipped] at h
  linarith only [h]

theorem balancedImpossible (m a b : ℝ) (ha : 0 < a) (hb : a = b)
    (h : m*b ≤ (m-1)*a) : False := by
  subst b
  linarith

-- This also applies to sums of blocks, including the two Paley contrasts.
theorem energyGap (c w A B : Matrix I I ℝ) (m : ℝ) (hm : 0 < m)
    (hc : cᵀ*c = (m-1) • (1 : Matrix I I ℝ)) (hs : cᵀ = -c)
    (hw : wᵀ*w = m • (1 : Matrix I I ℝ)) :
    2*(2*m-1)*mass B - 4*(m-1)*mass A ≤
      (2*m-1)*mass (c*Aᵀ + A*c + (w*Bᵀ+w*Bᵀ)) := by
  have h := squareGap (c*Aᵀ + A*c) (w*Bᵀ+w*Bᵀ) (2*m-1)
  rw [double, scaleLeft w Bᵀ m hw, flipped] at h
  apply le_of_mul_le_mul_left _ hm
  linarith only [h, mul_le_mul_of_nonneg_left (tileBound c A m hc hs) hm.le]

#print axioms entries
#print axioms positive
#print axioms flipped
#print axioms double
#print axioms parallelogram
#print axioms squareGap
#print axioms scaleLeft
#print axioms tileBound
#print axioms triangular
#print axioms balancedImpossible
#print axioms energyGap
end Tail
