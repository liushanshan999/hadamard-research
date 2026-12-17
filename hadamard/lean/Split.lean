import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
open scoped Kronecker
namespace Split

variable {I J : Type} [Fintype I] [Fintype J]

theorem tensorGram (U V : Matrix I I ℤ) (A B : Matrix J J ℤ)
    (hu : U * Vᵀ = -(V * Uᵀ)) (ha : A * Bᵀ = B * Aᵀ) :
    (U ⊗ₖ A + V ⊗ₖ B) * (U ⊗ₖ A + V ⊗ₖ B)ᵀ =
      (U * Uᵀ) ⊗ₖ (A * Aᵀ) + (V * Vᵀ) ⊗ₖ (B * Bᵀ) := by
  have ht (X : Matrix I I ℤ) (Y : Matrix J J ℤ) :
      (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ := rfl
  have hc : (U * Vᵀ) ⊗ₖ (A * Bᵀ) = -((V * Uᵀ) ⊗ₖ (B * Aᵀ)) := by
    rw [hu, ha]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [kronecker_apply, neg_apply, neg_mul]
  simp only [transpose_add, ht, add_mul, mul_add, ← mul_kronecker_mul, hc]
  abel

theorem mate (U V : Matrix I I ℤ) (A B : Matrix J J ℤ)
    (hu : U * Vᵀ = V * Uᵀ) (ha : A * Bᵀ = B * Aᵀ) :
    (U ⊗ₖ A) * (V ⊗ₖ B)ᵀ = (V ⊗ₖ B) * (U ⊗ₖ A)ᵀ := by
  change (U ⊗ₖ A) * (Vᵀ ⊗ₖ Bᵀ) = (V ⊗ₖ B) * (Uᵀ ⊗ₖ Aᵀ)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hu, ha]

theorem skewMate (Y H : Matrix I I ℤ) (hy : Yᵀ = -Y)
    (hh : Hᵀ = H) (h : Y * H = -(H * Y)) :
    Y * Hᵀ = H * Yᵀ := by rw [hy, hh, h, Matrix.mul_neg]

theorem sumSquares {T : Type} (s : Finset T) (A : T → Matrix I I ℤ)
    (ha : ∀ i j, i ≠ j → A i * (A j)ᵀ = -(A j * (A i)ᵀ)) :
    (∑ i ∈ s, A i) * (∑ i ∈ s, A i)ᵀ = ∑ i ∈ s, A i * (A i)ᵀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : A i * (∑ j ∈ s, A j)ᵀ = -((∑ j ∈ s, A j) * (A i)ᵀ) := by
      rw [transpose_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => ha i j (by rintro rfl; contradiction)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, transpose_add, add_mul,
      mul_add, mul_add, ih, hc]
    abel

-- The eigenvalue on the all-ones line has integral slope and bounded offset.
theorem coefficientBounds (p x y : ℤ) (hp : 16 ≤ p) (hy : -8 ≤ y ∧ y ≤ 8) :
    p^2*x^2 ≤ 4*(p*x+y)^2 ∧
    p^2*x^2 - 16*p*x^2 ≤ (p*x+y)^2 ∧
    (p*x+y)^2 ≤ p^2*x^2 + 16*p*x^2 + 64 := by
  have hxy : -8*x^2 ≤ x*y ∧ x*y ≤ 8*x^2 := by
    rcases le_total 0 x with hx|hx
    · have hs : x ≤ x^2 := by
        by_cases he : x = 0
        · simp [he]
        nlinarith [show 1 ≤ x by omega]
      constructor <;> nlinarith [mul_nonneg hx (show 0 ≤ y+8 by omega),
        mul_nonneg hx (show 0 ≤ 8-y by omega)]
    · have hs : -x ≤ x^2 := by
        by_cases he : x = 0
        · simp [he]
        nlinarith [show x ≤ -1 by omega]
      constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ y+8 by omega),
        mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ 8-y by omega)]
  have hp' : 0 ≤ p := by omega
  have hlow := mul_le_mul_of_nonneg_left hxy.1 hp'
  have hhigh := mul_le_mul_of_nonneg_left hxy.2 hp'
  have hs : y^2 ≤ 64 := by
    nlinarith [mul_nonneg (show 0 ≤ 8-y by omega) (show 0 ≤ y+8 by omega)]
  refine ⟨?_, by nlinarith [sq_nonneg y], by nlinarith⟩
  by_cases hx : x = 0
  · rw [hx]; nlinarith [sq_nonneg y]
  have hx' : 1 ≤ x^2 := by
    rcases lt_or_gt_of_ne hx with h|h
    · nlinarith [show x ≤ -1 by omega]
    · nlinarith [show 1 ≤ x by omega]
  have hpx := mul_le_mul_of_nonneg_left hx' (sq_nonneg p)
  nlinarith [sq_nonneg (p*x+2*y)]

def mass {T : Type} [Fintype T] (a : T → ℤ) : ℤ := ∑ i, a i ^ 2

theorem oneDirection (p n : ℤ) (a b : I → ℤ) (hp : 16 ≤ p)
    (hb : ∀ i, -8 ≤ b i ∧ b i ≤ 8)
    (hn : ∑ i, (p*a i+b i)^2 = n)
    (hh : 4*p*(Fintype.card I : ℤ) ≤ n) :
    p^3*mass a ≤ p*n+64*n ∧ p*n ≤ p^3*mass a+80*n := by
  have h i := coefficientBounds p (a i) (b i) hp (hb i)
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.1)
  have h3 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.2)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2 h3
  have hp' : 0 ≤ p := by omega
  unfold mass
  constructor <;> linarith only [h1, hh, mul_le_mul_of_nonneg_left h2 hp',
    mul_le_mul_of_nonneg_left h3 hp']

theorem imbalance (p n : ℤ) (a b c d : I → ℤ) (hp : 16 ≤ p)
    (hb : ∀ i, -8 ≤ b i ∧ b i ≤ 8) (hd : ∀ i, -8 ≤ d i ∧ d i ≤ 8)
    (h2 : ∑ i, (p*a i+b i)^2 = n) (h3 : ∑ i, (p*c i+d i)^2 = n)
    (hh : 4*p*(Fintype.card I : ℤ) ≤ n) :
    p^3 * |mass a - mass c| ≤ 144*n := by
  have ha := oneDirection p n a b hp hb h2 hh
  have hc := oneDirection p n c d hp hd h3 hh
  rcases le_total (mass c) (mass a) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith

theorem oddTemplate (p n a c k d z : ℤ) (hp : 16 ≤ p)
    (hk : 2 ∣ k) (hd : ¬2 ∣ d) (he : a-c = 16*(k*z-3*d))
    (hb : p^3 * |a-c| ≤ 144*n) : p^3 ≤ 9*n := by
  obtain ⟨v,rfl⟩ := hk
  have hx : 16 ≤ |a-c| := by
    rw [he, show 2*v*z = 2*(v*z) by ring]
    rcases le_total 0 (16*(2*(v*z)-3*d)) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have h0 : 0 ≤ p^3 := pow_nonneg (by omega) _
  linarith only [hb, mul_le_mul_of_nonneg_left hx h0]

theorem balancedSquares (p u t : ℝ) (hu : u^2 = p) :
    4 + (4-4*u)^2 + t*(2+4*u)^2 + (t-2)*(2-4*u)^2 =
      4*(2*t-1)+16*(1+(2*t-1)*p) := by
  rw [← hu]
  ring

theorem balancedOrdinary (p t : ℤ) :
    4*p^2+4*(2*t-2) - (4*p+4*(2*t-2)) = 4*p*(p-1) := by ring

#print axioms tensorGram
#print axioms mate
#print axioms skewMate
#print axioms sumSquares
#print axioms coefficientBounds
#print axioms oneDirection
#print axioms imbalance
#print axioms oddTemplate
#print axioms balancedSquares
#print axioms balancedOrdinary
end Split
