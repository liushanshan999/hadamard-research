import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ShadowPositive

variable {I A : Type} [Fintype I] [DecidableEq I]

def dropOne (u : I → ℕ) (i : I) : I → ℕ :=
  fun k => u k - if k = i then 1 else 0

theorem dropWeight (u : I → ℕ) (i : I) (hi : 0 < u i) :
    (∑ k, dropOne u i k) + 1 = ∑ k, u k := by
  have h (k : I) : dropOne u i k + (if k = i then 1 else 0) = u k := by
    by_cases he : k = i
    · subst k
      simp [dropOne]
      omega
    · simp [dropOne, he]
  simpa [Finset.sum_add_distrib] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h k)

theorem dropUnique (t : A → I → ℕ) (j : ℕ)
    (mass : ∀ a, ∑ k, t a k = j)
    (sep : ∀ a b, a ≠ b → (∑ k, min (t a k) (t b k)) + 2 ≤ j)
    (a b : A) (i l : I) (hi : 0 < t a i)
    (eq : dropOne (t a) i = dropOne (t b) l) : a = b ∧ i = l := by
  have hab : a = b := by
    by_contra ne
    have h : (∑ k, dropOne (t a) i k) ≤ ∑ k, min (t a k) (t b k) := by
      apply Finset.sum_le_sum
      intro k _
      apply le_min
      · exact Nat.sub_le _ _
      · rw [eq]
        exact Nat.sub_le _ _
    have := dropWeight (t a) i hi
    have := sep a b ne
    have := mass a
    omega
  subst b
  refine ⟨rfl, ?_⟩
  by_contra ne
  have hs := congrFun eq i
  simp [dropOne, ne] at hs
  omega

def mult (v t : ℕ) : ℕ := if t = 0 then 1 else if t = 1 then v-1 else 2

theorem localCost (v t : ℕ) (hv : v ≤ 4) (ht : 2*t ≤ v) :
    t * mult v t ≤ 3 * mult v (t-1) := by
  have h : t = 0 ∨ t = 1 ∨ (t = 2 ∧ v = 4) := by omega
  rcases h with h|h|⟨h, he⟩
  · simp [h]
  · simp [h, mult]; omega
  · subst t v; decide

theorem productCost (v u : I → ℕ) (hv : ∀ k, v k ≤ 4)
    (hu : ∀ k, 2*u k ≤ v k) (i : I) :
    u i * (∏ k, mult (v k) (u k)) ≤
      3 * ∏ k, mult (v k) (dropOne u i k) := by
  have he : (∏ k ∈ Finset.univ.erase i, mult (v k) (dropOne u i k)) =
      ∏ k ∈ Finset.univ.erase i, mult (v k) (u k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [dropOne, (Finset.mem_erase.mp hk).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => mult (v k) (dropOne u i k))
        (Finset.mem_univ i), he, ← mul_assoc, ← mul_assoc]
  simpa [dropOne] using Nat.mul_le_mul_right
    (∏ k ∈ Finset.univ.erase i, mult (v k) (u k)) (localCost (v i) (u i) (hv i) (hu i))

theorem kernelCount [Fintype A] (v : I → ℕ) (t : A → I → ℕ) (j : ℕ)
    (hv : ∀ k, v k ≤ 4) (ht : ∀ a k, 2*t a k ≤ v k)
    (mass : ∀ a, ∑ k, t a k = j)
    (sep : ∀ a b, a ≠ b → (∑ k, min (t a k) (t b k)) + 2 ≤ j)
    (pool : Finset (I → ℕ))
    (cover : ∀ a i, 0 < t a i → dropOne (t a) i ∈ pool) :
    j * (∑ a, ∏ k, mult (v k) (t a k)) ≤
      3 * ∑ u ∈ pool, ∏ k, mult (v k) (u k) := by
  classical
  let B := Finset.univ.filter (fun x : A × I => 0 < t x.1 x.2)
  let f := fun x : A × I => dropOne (t x.1) x.2
  let w := fun u : I → ℕ => ∏ k, mult (v k) (u k)
  have inj : Set.InjOn f (↑B) := by
    intro x hx y _ eq
    obtain ⟨h₁,h₂⟩ := dropUnique t j mass sep x.1 y.1 x.2 y.2
      (Finset.mem_filter.mp hx).2 eq
    exact Prod.ext h₁ h₂
  have sub : B.image f ⊆ pool := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact cover _ _ (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ B, t x.1 x.2 * w (t x.1) := by
      unfold B
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mass a, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < t a i
      · simp [h, w]
      · simp [Nat.eq_zero_of_not_pos h]
    _ ≤ ∑ x ∈ B, 3 * w (f x) :=
      Finset.sum_le_sum (fun x _ => productCost v (t x.1) hv (ht x.1) x.2)
    _ = 3 * ∑ u ∈ B.image f, w u := by rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset sub)

theorem truncate {T : Type} [Fintype T] (c z u : T → ℚ)
    (h : ∀ i, 0 ≤ z i) (cap : ∀ i, z i ≤ u i) :
    (∑ i, c i * z i) ≤ ∑ i, max (c i) 0 * u i := by
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (h i)).trans
    (mul_le_mul_of_nonneg_left (cap i) (le_max_right _ _))

theorem fiveLower (w cost mean bound : ℚ) (hw : 0 < w)
    (h : 1 ≤ cost + w * mean) (hb : cost + w * bound < 1) : bound < mean := by
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith

theorem oppositeOrbits (p r a b : ℕ) (hp : 0 < p)
    (ha : a ≤ p*r) (hb : p*b < a) : 2*p*(b+1) ≤ 2*p*r := by
  have h : b < r := lt_of_mul_lt_mul_left (hb.trans_le ha) hp.le
  exact Nat.mul_le_mul_left _ h

#print axioms dropWeight
#print axioms dropUnique
#print axioms localCost
#print axioms productCost
#print axioms kernelCount
#print axioms truncate
#print axioms fiveLower
#print axioms oppositeOrbits
end ShadowPositive
