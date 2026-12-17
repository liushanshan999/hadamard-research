import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace SparseCover

variable {M L X : Type} [DecidableEq L]

theorem equalLabelMass (S : Finset M) (f : M → L) (p : M → ℝ) (C : ℝ)
    (hp : ∀ m ∈ S, 0 ≤ p m)
    (cap : ∀ j, (∑ m ∈ S with f m = j, p m) ≤ C) :
    (∑ m ∈ S, ∑ n ∈ S with f n = f m, p m * p n) ≤ C * ∑ m ∈ S, p m := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← Finset.mul_sum, mul_comm C]
  exact mul_le_mul_of_nonneg_left (cap _) (hp m hm)

theorem weightedCS (S : Finset M) (p q : M → ℝ) (hq : ∀ m ∈ S, 0 < q m) :
    (∑ m ∈ S, p m)^2 ≤ (∑ m ∈ S, (q m)⁻¹) * ∑ m ∈ S, q m * p m^2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S
    (fun m hm => inv_nonneg.mpr (hq m hm).le)
    (fun m hm => mul_nonneg (hq m hm).le (sq_nonneg _)) ?_
  intro m hm
  rw [← mul_assoc, inv_mul_cancel₀ (hq m hm).ne', one_mul]

variable [Fintype X]

-- Each covered start chooses one mask. The choices need not be independent.
theorem allocatedMass (S : Finset M) (p : M → ℝ) (w c : X → ℝ) (k : M → X → ℝ)
    (alloc : ∀ m ∈ S, p m = ∑ x, w x * k m x)
    (choose : ∀ x, ∑ m ∈ S, k m x = c x) :
    ∑ m ∈ S, p m = ∑ x, w x * c x := by
  rw [Finset.sum_congr rfl alloc, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, choose]

-- Mask translation is an involution on the ambient cube, not on the target.
theorem reverseMask (w b : X → ℝ) (τ : X → X) (k hit : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (inv : Function.Involutive τ) (pres : ∀ x, w (τ x) = w x)
    (dom : ∀ x, k x ≤ b (τ x) * hit (τ x)) :
    (∑ x, w x * k x) ≤ ∑ y, w y * b y * hit y := by
  let e : X ≃ X := ⟨τ, τ, inv, inv⟩
  calc
    _ ≤ ∑ x, w (τ x) * b (τ x) * hit (τ x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [pres, mul_assoc]
      exact mul_le_mul_of_nonneg_left (dom x) (hw x)
    _ = _ := e.sum_comp (fun y => w y * b y * hit y)

theorem reverseMass (S : Finset M) (p q : M → ℝ) (w b : X → ℝ) (hit : M → X → ℝ)
    (hp : ∀ m ∈ S, 0 ≤ p m) (hq : ∀ m ∈ S, 0 < q m)
    (rev : ∀ m ∈ S, p m ≤ ∑ y, w y * b y * hit m y) :
    (∑ m ∈ S, q m * p m^2) ≤ ∑ y, w y * b y * ∑ m ∈ S, q m * p m * hit m y := by
  calc
    _ ≤ ∑ m ∈ S, q m * p m * ∑ y, w y * b y * hit m y := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (rev m hm) (mul_nonneg (hq m hm).le (hp m hm))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem targetCS (w b D : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ y, w y * b y * D y)^2 ≤ (∑ y, w y * b y^2) * ∑ y, w y * D y^2 := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun y _ => mul_nonneg (hw y) (sq_nonneg _))
    (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) (fun _ _ => by ring)

-- Combining both Cauchy bounds requires no division by the covered mass.
theorem coverBound (S : Finset M) (p q : M → ℝ) (w b : X → ℝ) (hit : M → X → ℝ)
    (hp : ∀ m ∈ S, 0 ≤ p m) (hq : ∀ m ∈ S, 0 < q m) (hw : ∀ x, 0 ≤ w x)
    (rev : ∀ m ∈ S, p m ≤ ∑ y, w y * b y * hit m y) :
    (∑ m ∈ S, p m)^4 ≤ (∑ m ∈ S, (q m)⁻¹)^2 *
      ((∑ y, w y * b y^2) * ∑ y, w y * (∑ m ∈ S, q m * p m * hit m y)^2) := by
  have hi : 0 ≤ ∑ m ∈ S, (q m)⁻¹ :=
    Finset.sum_nonneg fun m hm => inv_nonneg.mpr (hq m hm).le
  have step := (weightedCS S p q hq).trans
    (mul_le_mul_of_nonneg_left (reverseMass S p q w b hit hp hq rev) hi)
  have lift := pow_le_pow_left₀ (sq_nonneg _) step 2
  rw [← pow_mul, mul_pow] at lift
  exact lift.trans (mul_le_mul_of_nonneg_left (targetCS w b _ hw) (sq_nonneg _))

-- For a fixed first mask, group second masks by their exact common labels.
theorem labelBudget (S : Finset M) (O : Finset L) (p : M → ℝ)
    (f : M → Finset L) (h : Finset L → ℕ) (hp : ∀ m ∈ S, 0 ≤ p m)
    (inside : ∀ m ∈ S, f m ⊆ O)
    (cap : ∀ J ⊆ O, (2 : ℝ) ^ h J * (∑ m ∈ S with J ⊆ f m, p m) ≤ 2 ^ J.card) :
    (∑ m ∈ S, (2 : ℝ) ^ h (f m) * p m) ≤ 3 ^ O.card := by
  have maps : ∀ m ∈ S, f m ∈ O.powerset :=
    fun m hm => Finset.mem_powerset.mpr (inside m hm)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ J ∈ O.powerset, (2 : ℝ) ^ J.card := by
      refine Finset.sum_le_sum fun J hJ => ?_
      calc
        _ = (2 : ℝ) ^ h J * (∑ m ∈ S with f m = J, p m) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
        _ ≤ (2 : ℝ) ^ h J * (∑ m ∈ S with J ⊆ f m, p m) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (pow_nonneg zero_le_two _)
          · intro m hm
            obtain ⟨hs, he⟩ := Finset.mem_filter.mp hm
            exact Finset.mem_filter.mpr ⟨hs, he.ge⟩
          · exact fun m hm _ => hp m (Finset.mem_filter.mp hm).1
        _ ≤ _ := cap J (Finset.mem_powerset.mp hJ)
    _ = 3 ^ O.card := by
      simpa only [Finset.prod_const, show (2 : ℝ) + 1 = 3 by ring] using
        (Finset.prod_add_one (f := fun _ : L => (2 : ℝ)) O).symm

theorem maskSecondMoment (S : Finset M) (O : Finset L) (p q : M → ℝ)
    (w : X → ℝ) (hit : M → X → ℝ) (K : M → M → Finset L) (h : Finset L → ℕ)
    (hp : ∀ m ∈ S, 0 ≤ p m) (inside : ∀ m ∈ S, ∀ n ∈ S, K m n ⊆ O)
    (pair : ∀ m ∈ S, ∀ n ∈ S, q m * q n * (∑ x, w x * hit m x * hit n x) ≤
      2 ^ O.card * 2 ^ h (K m n))
    (cap : ∀ m ∈ S, ∀ J ⊆ O, (2 : ℝ) ^ h J * (∑ n ∈ S with J ⊆ K m n, p n) ≤
      2 ^ J.card) :
    (∑ x, w x * (∑ m ∈ S, q m * p m * hit m x)^2) ≤ 6 ^ O.card * ∑ m ∈ S, p m := by
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, (p m * p n) *
        (q m * q n * ∑ x, w x * hit m x * hit n x) := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      calc
        _ ≤ (p m * 2 ^ O.card) * ∑ n ∈ S, (2 : ℝ) ^ h (K m n) * p n := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn => ?_
          exact (mul_le_mul_of_nonneg_left (pair m hm n hn)
            (mul_nonneg (hp m hm) (hp n hn))).trans_eq (by ring)
        _ ≤ (p m * 2 ^ O.card) * 3 ^ O.card :=
          mul_le_mul_of_nonneg_left (labelBudget S O p (K m) h hp (inside m hm) (cap m hm))
            (mul_nonneg (hp m hm) (pow_nonneg zero_le_two _))
        _ = _ := by rw [mul_assoc, ← mul_pow, show (2 : ℝ) * 3 = 6 by ring, mul_comm]

-- The target is an indicator in the application, so its squared mass is beta.
theorem cubicCover (S : Finset M) (O : Finset L) (p q : M → ℝ)
    (w b : X → ℝ) (hit : M → X → ℝ) (K : M → M → Finset L) (h : Finset L → ℕ)
    (hp : ∀ m ∈ S, 0 ≤ p m) (hq : ∀ m ∈ S, 0 < q m) (hw : ∀ x, 0 ≤ w x)
    (rev : ∀ m ∈ S, p m ≤ ∑ x, w x * b x * hit m x)
    (inside : ∀ m ∈ S, ∀ n ∈ S, K m n ⊆ O)
    (pair : ∀ m ∈ S, ∀ n ∈ S, q m * q n * (∑ x, w x * hit m x * hit n x) ≤
      2 ^ O.card * 2 ^ h (K m n))
    (cap : ∀ m ∈ S, ∀ J ⊆ O, (2 : ℝ) ^ h J * (∑ n ∈ S with J ⊆ K m n, p n) ≤
      2 ^ J.card) :
    (∑ m ∈ S, p m)^3 ≤ 6 ^ O.card * (∑ x, w x * b x^2) * (∑ m ∈ S, (q m)⁻¹)^2 := by
  have hb : 0 ≤ ∑ x, w x * b x^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rcases (Finset.sum_nonneg hp).eq_or_lt with hz | hs
  · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) _) hb) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hs
  have moment := maskSecondMoment S O p q w hit K h hp inside pair cap
  calc
    _ = (∑ m ∈ S, p m)^4 := by ring
    _ ≤ _ := (coverBound S p q w b hit hp hq hw rev).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moment hb)
        (sq_nonneg _)).trans_eq (by ring))

#print axioms equalLabelMass
#print axioms weightedCS
#print axioms allocatedMass
#print axioms reverseMask
#print axioms reverseMass
#print axioms targetCS
#print axioms coverBound
#print axioms labelBudget
#print axioms maskSecondMoment
#print axioms cubicCover
end SparseCover
