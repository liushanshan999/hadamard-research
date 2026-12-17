import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace TurynCompression

-- Equality of the inner product and the projected energy fixes every nonzero sign.
theorem transfer (s : Finset ℕ) (f h : ℕ → ℤ)
    (hf : ∀ i ∈ s, -1 ≤ f i ∧ f i ≤ 1)
    (hh : ∀ i ∈ s, h i = 0 ∨ h i = 1 ∨ h i = -1)
    (he : ∑ i ∈ s, f i * h i = ∑ i ∈ s, h i ^ 2) :
    ∀ i ∈ s, h i = 0 ∨ f i = h i := by
  intro i hi
  by_contra hne
  have hlt : ∑ j ∈ s, f j * h j < ∑ j ∈ s, h j ^ 2 := by
    apply Finset.sum_lt_sum
    · intro j hj
      have := hf j hj
      rcases hh j hj with h0 | h1 | hm <;> simp [*]
      omega
    · refine ⟨i, hi, ?_⟩
      have := hf i hi
      rcases hh i hi with h0 | h1 | hm <;> simp [*] at hne ⊢ <;> omega
  exact (ne_of_lt hlt) he

-- With c = ab-2d, the odd representative changes the mod-four sign.
theorem wrapSign (a b c d : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hd : d % 2 = 1) (hc : c = a*b-2*d) :
    (c-1)/2 % 2 ≠ ((a-1)/2 + (b-1)/2) % 2 := by
  have h : c = 4*((a/2)*(b/2)) + 2*(a/2+b/2)+1-2*d := by
    calc
      c = (2*(a/2)+1)*(2*(b/2)+1)-2*d := by
        rw [show 2*(a/2)+1 = a by omega, show 2*(b/2)+1 = b by omega, hc]
      _ = _ := by ring
  omega

theorem localOrders (a b j : ℕ) (hb : b ≤ a) (hj : j ≤ a)
    (hne : a ≤ b+j) : b+j-a ≤ a ∧ b+j = a + (b+j-a) := by
  omega

theorem fieldBudget (n r d t T x : ℝ) (hn : 0 < n)
    (hs : x^2 = n)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (he : n*t = r*d)
    (ha : r ≤ 3*T^7*x) (hb : d ≤ 12*T^7*x) :
    t ≤ 36*T^14 := by
  have hp := mul_le_mul ha hb hd (le_trans hr ha)
  apply le_of_mul_le_mul_left _ hn
  rw [he]
  calc
    r*d ≤ _ := hp
    _ = n*(36*T^14) := by rw [← hs]; ring

theorem highOrder (n r d T x L : ℝ) (hx : 0 < x) (hs : x^2 = n)
    (ht : 0 ≤ T) (hd : 0 ≤ d) (hu : n ≤ r*d)
    (hr : r ≤ 3*T^7*x) (hc : 15*T^11*L^2 < x) :
    5*L^2*T^4 < d := by
  by_contra! h
  have hb := mul_le_mul hr h hd (show 0 ≤ 3*T^7*x from
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht _)) hx.le)
  linarith [mul_lt_mul_of_pos_right hc hx]

theorem collisionCount (s : Finset ℕ) (sizes : ℕ → ℝ) :
    (∑ i ∈ s, sizes i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, sizes i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) sizes

theorem robustPeak (v w : ℕ → ℤ) (s : Finset ℕ) (L R : ℤ)
    (hL : 0 < L) (hw : 0 < ∑ i ∈ s, w i ^ 2)
    (hd : L ≤ ∑ i ∈ s, w i * v i)
    (hg : (∑ i ∈ s, w i ^ 2) * R < L^2) :
    R < ∑ i ∈ s, v i ^ 2 := by
  apply lt_of_mul_lt_mul_left _ hw.le
  exact lt_of_lt_of_le hg (le_trans (pow_le_pow_left₀ hL.le hd 2)
    (Finset.sum_mul_sq_le_sq_mul_sq s w v))

-- Use conjugate entries for W and y in the cyclic polynomial ring.
theorem blockGram {R : Type} [CommRing R]
    (V W : Fin 4 → Fin 4 → R) (x y : Fin 4 → R) (c : R)
    (hg : ∀ i j, (∑ r, W r i * V r j) = if i = j then c else 0) :
    (∑ r, (∑ i, W r i * y i) * ∑ j, V r j * x j) =
      c * ∑ i, y i * x i := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have step (j : Fin 4) :
      (∑ r, W r i * y i * (V r j * x j)) =
        (if i = j then c else 0) * (y i * x j) := by
    rw [← hg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [step]
  simp [ite_mul]

-- Each term is the difference of total correlations at block lags 1 and 7.
theorem oddBlockGap (L : ℕ) (hL : L % 2 = 1) (gap : Fin L → ℤ)
    (hg : ∀ i, gap i % 8 = 4) :
    (∑ i, gap i) % 8 = 4 := by
  have step (i : Fin L) : gap i = 8 * (gap i / 8) + 4 := by
    have := hg i
    omega
  rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

#print axioms transfer
#print axioms wrapSign
#print axioms localOrders
#print axioms fieldBudget
#print axioms highOrder
#print axioms collisionCount
#print axioms robustPeak
#print axioms blockGram
#print axioms oddBlockGap
end TurynCompression
