import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace SliceBounds

variable {X Y : Type}

-- The mask fractions T use the row-sum distribution v, without conditioning on M.
theorem maskLoss (B : Finset Y) (v T : Y → ℝ) (l : ℝ)
    (hv : ∀ y ∈ B, 0 ≤ v y) (total : ∑ y ∈ B, v y = 1)
    (rangeT : ∀ y ∈ B, 1-l ≤ T y ∧ T y ≤ 1) :
    (∑ y ∈ B, v y * T y^2) - 2 * (∑ y ∈ B, v y * T y) + 1 ≤ l^2 := by
  calc
    _ = ∑ y ∈ B, v y * (1-T y)^2 := by
      conv_lhs => rw [← total]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ y ∈ B, v y * l^2 := by
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨ht, hu⟩ := rangeT y hy
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith : 1-T y ≤ l) 2) (hv y hy)
    _ = _ := by rw [← Finset.sum_mul, total, one_mul]

theorem centeredMass (A : Finset X) (w Z : X → ℝ) (μ : ℝ) (hw : ∀ x ∈ A, 0 ≤ w x) :
    (∑ x ∈ A with Z x = 0, w x) * μ^2 ≤
      (∑ x ∈ A, w x * Z x^2) - 2*μ * (∑ x ∈ A, w x * Z x) + μ^2 * ∑ x ∈ A, w x := by
  simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  split
  · rw [‹Z x = 0›]
    exact le_of_eq (by ring)
  · linarith only [mul_nonneg (hw x hx) (sq_nonneg (Z x - μ))]

-- The weights w are restricted to the event A. Only v has total mass one here.
theorem zeroMass (A : Finset X) (w Z : X → ℝ) (B : Finset Y) (v T : Y → ℝ)
    (p μ l e₁ e₂ d ε : ℝ) (hp : 0 < p) (hm : 0 < μ)
    (hw : ∀ x ∈ A, 0 ≤ w x) (hv : ∀ y ∈ B, 0 ≤ v y) (total : ∑ y ∈ B, v y = 1)
    (rangeT : ∀ y ∈ B, 1-l ≤ T y ∧ T y ≤ 1)
    (mass : ∑ x ∈ A, w x ≤ p*(1+ε))
    (first : p*μ*((∑ y ∈ B, v y * T y) - e₁) ≤ ∑ x ∈ A, w x * Z x)
    (second : (∑ x ∈ A, w x * Z x^2) ≤ p*μ^2*((∑ y ∈ B, v y * T y^2) + e₂ + d)) :
    (∑ x ∈ A with Z x = 0, w x) ≤ p*(l^2 + 2*e₁ + e₂ + d + ε) := by
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  have loss := mul_le_mul_of_nonneg_left (maskLoss B v T l hv total rangeT)
    (mul_nonneg hp.le (sq_nonneg μ))
  have h₁ := mul_le_mul_of_nonneg_left first hm.le
  have h₀ := mul_le_mul_of_nonneg_left mass (sq_nonneg μ)
  linarith only [centeredMass A w Z μ hw, second, h₁, h₀, loss]

theorem conditionalMass (a z p b ε : ℝ) (hp : 0 < p) (he : ε < 1)
    (lower : p*(1-ε) ≤ a) (upper : z ≤ p*b) (hz : 0 ≤ z) :
    z/a ≤ b/(1-ε) := by
  have hu := sub_pos.mpr he
  have ha := lt_of_lt_of_le (mul_pos hp hu) lower
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right (hz.trans upper) hp
  rw [div_le_div_iff₀ ha hu]
  linarith only [mul_le_mul_of_nonneg_right upper hu.le, mul_le_mul_of_nonneg_left lower hb]

theorem positiveMass (A : Finset X) (w Z : X → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x)
    (hz : ∀ x ∈ A, 0 ≤ Z x) :
    (∑ x ∈ A, w x * Z x)^2 ≤ (∑ x ∈ A with 0 < Z x, w x) * ∑ x ∈ A, w x * Z x^2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul A ?_
    (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)) ?_
  · intro x hx
    split
    · exact hw x hx
    · exact le_rfl
  · intro x hx
    split
    · ring
    · have eq := le_antisymm (not_lt.mp ‹¬0 < Z x›) (hz x hx)
      simp [eq]

#print axioms maskLoss
#print axioms centeredMass
#print axioms zeroMass
#print axioms conditionalMass
#print axioms positiveMass
end SliceBounds
