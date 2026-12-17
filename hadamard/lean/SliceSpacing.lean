import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace SliceSpacing
open scoped ComplexConjugate

variable {G T : Type} [Fintype G] [Fintype T]

theorem energy [DecidableEq G] (χ : T → G → ℂ) (g : G → ℂ)
    (orth : ∀ x y, ∑ t, conj (χ t x) * χ t y =
      if x = y then (Fintype.card G : ℂ) else 0) :
    (∑ t, ‖∑ x, g x * χ t x‖ ^ 2) = (Fintype.card G : ℝ) * ∑ x, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self, map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, (conj (g x) * g y) * ∑ t, conj (χ t x) * χ t y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      simp_rw [orth]
      simp [mul_comm]

variable [AddCommGroup G]

theorem correlationTransform (χ g : G → ℂ)
    (factor : ∀ x y, χ (y-x) = conj (χ x) * χ y) :
    (∑ h, (∑ x, conj (g x) * g (x+h)) * χ h) = (‖∑ x, g x * χ x‖ ^ 2 : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum]
  simp only [Finset.sum_mul, map_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let e : G ≃ G := ⟨(x + ·), (· - x), fun z => by simp, fun z => by simp⟩
  calc
    _ = ∑ h, conj (g x) * conj (χ x) * (g (x+h) * χ (x+h)) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      have hh := factor x (x+h)
      rw [add_sub_cancel_left] at hh
      rw [hh]
      ring
    _ = _ := e.sum_comp (fun y => conj (g x) * conj (χ x) * (g y * χ y))

-- Both transforms and differences are unnormalized sums.
theorem fourthMoment [DecidableEq G] (χ : T → G → ℂ) (g : G → ℂ)
    (factor : ∀ t x y, χ t (y-x) = conj (χ t x) * χ t y)
    (orth : ∀ x y, ∑ t, conj (χ t x) * χ t y =
      if x = y then (Fintype.card G : ℂ) else 0) :
    (∑ t, ‖∑ x, g x * χ t x‖ ^ 4) =
      (Fintype.card G : ℝ) * ∑ h, ‖∑ x, conj (g x) * g (x+h)‖ ^ 2 := by
  rw [← energy χ (fun h => ∑ x, conj (g x) * g (x+h)) orth]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [correlationTransform (χ t) g (factor t), Complex.sq_norm, Complex.normSq_ofReal]
  ring

variable {K : Type} [CommRing K]

-- Pair the off-diagonal terms (i,j) and (j,i) in characteristic two.
omit [AddCommGroup G] in
theorem alternating (h2 : ∀ a : K, a+a = 0) (M : G → G → K)
    (sym : ∀ i j, M i j = M j i) (diag : ∀ i, M i i = 0) (h : G → K) :
    (∑ i, ∑ j, h i * h j * M i j) = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ => Finset.mem_univ _) (fun _ => rfl)
  · rintro ⟨i,j⟩
    change h i * h j * M i j + h j * h i * M j i = 0
    rw [sym j i, mul_comm (h j), h2]
  · rintro ⟨i,j⟩ hn he
    have eq : j = i := congrArg Prod.fst he
    subst j
    exact hn (by simp [diag])

-- Odd-order translation-invariant kernels. The diagonal vanishes by reflection.
theorem evenKernelOrthogonal (h2 : ∀ a : K, a+a = 0)
    (odd : ∀ x : G, x+x = 0 → x = 0)
    (R S h : G → K) (r0 : R 0 = 0)
    (re : ∀ i, R (-i) = R i) (se : ∀ i, S (-i) = S i) :
    (∑ t, (∑ i, h i * R (t-i)) * ∑ j, h j * S (t-j)) = 0 := by
  let M := fun i j : G => ∑ t, R (t-i) * S (t-j)
  have sym (i j : G) : M i j = M j i := by
    let e : G ≃ G := ⟨(i+j - ·), (i+j - ·), sub_sub_cancel _, sub_sub_cancel _⟩
    calc
      _ = ∑ t, R (i+j-t-j) * S (i+j-t-i) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show i+j-t-j = -(t-i) by abel, show i+j-t-i = -(t-j) by abel, re, se]
      _ = _ := e.sum_comp (fun t => R (t-j) * S (t-i))
  have diag (i : G) : M i i = 0 := by
    refine Finset.sum_ninvolution (fun t => i+i-t) ?_ ?_ (fun _ => Finset.mem_univ _)
      (sub_sub_cancel _)
    · intro t
      rw [show i+i-t-i = -(t-i) by abel, re, se, h2]
    · intro t hn he
      change i+i-t = t at he
      have eq : t-i = 0 := odd _ (by
        calc
          _ = t - (i+i-t) := by abel
          _ = 0 := by rw [he, sub_self])
      exact hn (by rw [eq, r0, zero_mul])
  rw [← alternating h2 M sym diag h]
  simp only [M, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun t _ => by ring

#print axioms energy
#print axioms correlationTransform
#print axioms fourthMoment
#print axioms alternating
#print axioms evenKernelOrthogonal
end SliceSpacing
