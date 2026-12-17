import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Spacing

variable {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] {q : ℝ}

-- Orthogonality applied separately to the quadratic target and its polar difference.
theorem doubleExpansion (χ : K → K → ℝ) (f g : X → K) (a b : K)
    (orth : ∀ u v, (∑ s, χ s u * χ s v) = if u = v then q else 0) :
    (∑ s, ∑ t, χ s a * χ t b * ∑ x, χ s (f x) * χ t (g x)) =
      q^2 * ((Finset.univ.filter fun x => f x = a ∧ g x = b).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, s]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = (∑ s, χ s (f x) * χ s a) * ∑ t, χ t (g x) * χ t b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    _ = _ := by
      rw [orth, orth]
      by_cases ha : f x = a <;> by_cases hb : g x = b <;> simp [ha, hb, sq]

-- In the completed square the t-character is indexed by u(s) = sqrt(a/s).
-- A nonzero polar target leaves at most one s. At zero, sum over s first.
theorem groupedPhase [Field K] (χ : K → K → ℝ) (u : K → K) (a : K)
    (orth : ∀ y z, (∑ s, χ s y * χ s z) = if y = z then q else 0)
    (trivial : ∀ y, χ 0 y = 1) (atZero : ∀ s, χ s 0 = 1)
    (unit : ∀ s y, |χ s y| = 1)
    (root : ∀ s, s ≠ 0 → s * (u s)^2 = a) :
    (∑ s, if s = 0 then (0 : ℝ) else if a = u s then χ s 1 else 0) ≤ 1 := by
  by_cases ha : a = 0
  · subst a
    have sumχ : (∑ s, χ s 1) = 0 := by
      simpa only [atZero, mul_one, if_neg one_ne_zero] using orth 1 0
    have each (s : K) :
        (if s = 0 then (0 : ℝ) else if 0 = u s then χ s 1 else 0) =
          χ s 1 - (if s = 0 then 1 else 0) := by
      by_cases hs : s = 0
      · simp [hs, trivial]
      · have hu : u s = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (root s hs)).resolve_left hs)
        simp [hs, hu]
    simp_rw [each]
    rw [Finset.sum_sub_distrib, sumχ, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    linarith
  · rw [Finset.sum_eq_single a⁻¹]
    · split
      · exact zero_le_one
      · split
        · exact (le_abs_self _).trans_eq (unit _ _)
        · exact zero_le_one
    · intro s _ hne
      by_cases hs : s = 0
      · simp [hs]
      · have hu : a ≠ u s := by
          intro h
          have eq := root s hs
          rw [← h, sq, ← mul_assoc] at eq
          have hs1 : s * a = 1 := mul_right_cancel₀ ha (eq.trans (one_mul a).symm)
          exact hne (mul_right_cancel₀ ha (hs1.trans (inv_mul_cancel₀ ha).symm))
        simp [hs, hu]
    · simp

-- The Gauss sum and the linear cancellation are inputs, not separate
-- absolute-value estimates: the t-phase is needed for the q^3 error.
theorem activeCount [Field K] (χ : K → K → ℝ) (f g : X → K) (u : K → K) (a : K)
    (size : (Fintype.card K : ℝ) = q) (space : (Fintype.card X : ℝ) = q^8)
    (orth : ∀ y z, (∑ s, χ s y * χ s z) = if y = z then q else 0)
    (trivial : ∀ y, χ 0 y = 1) (atZero : ∀ s, χ s 0 = 1)
    (unit : ∀ s y, |χ s y| = 1)
    (linear : ∀ t, t ≠ 0 → (∑ x, χ t (g x)) = 0)
    (root : ∀ s, s ≠ 0 → s * (u s)^2 = a)
    (gauss : ∀ s, s ≠ 0 → ∀ t, (∑ x, χ s (f x) * χ t (g x)) = q^4 * χ t (u s)) :
    ((Finset.univ.filter fun x => f x = 1 ∧ g x = a).card : ℝ) ≤ q^6 + q^3 := by
  have hp : 0 < q := by
    rw [← size]
    exact_mod_cast Fintype.card_pos (α := K)
  let A (s t : K) := χ s 1 * χ t a * ∑ x, χ s (f x) * χ t (g x)
  let B (s : K) := if s = 0 then (0 : ℝ) else if a = u s then χ s 1 else 0
  have row (s : K) : (∑ t, A s t) = (if s = 0 then q^8 else 0) + q^5 * B s := by
    by_cases hs : s = 0
    · subst s
      rw [Finset.sum_eq_single 0]
      · simp [A, B, trivial, space]
      · intro t _ ht
        simp only [A, trivial, one_mul, linear t ht, mul_zero]
      · simp
    · calc
        _ = (χ s 1 * q^4) * ∑ t, χ t a * χ t (u s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold A
          rw [gauss s hs t]
          ring
        _ = _ := by
          rw [orth]
          by_cases hu : a = u s <;> simp [B, hs, hu]
          ring
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← doubleExpansion χ f g 1 a orth]
  change (∑ s, ∑ t, A s t) ≤ _
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    ← Finset.mul_sum]
  calc
    _ ≤ q^8 + q^5 * 1 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (groupedPhase χ u a orth trivial atZero unit root)
        (pow_nonneg hp.le 5))
    _ = _ := by ring

#print axioms doubleExpansion
#print axioms groupedPhase
#print axioms activeCount
end Spacing
