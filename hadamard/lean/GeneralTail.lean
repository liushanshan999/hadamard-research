import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
namespace GeneralTail

variable {I : Type} [Fintype I]

theorem overlap (K p x y r : ℤ) (hp : K-2 < p) (hk : 2 ≤ K)
    (hx : x = -2 ∨ x = 0 ∨ x = 2)
    (hb : -(2*(K-2)) ≤ r ∧ r ≤ 2*(K-2))
    (he : p*x = r) (hc : p*y = r) : x = 0 ∧ y = 0 := by
  have h : x = 0 := by
    rcases hx with h|h|h <;> rw [h] at he <;> linarith
  rw [h, mul_zero] at he
  exact ⟨h, (mul_eq_zero.mp (hc.trans he.symm)).resolve_left (by omega)⟩

-- A row with uniform parity and even length has even sum.
theorem evenRow (v : I → ℤ) (c : ℤ)
    (hm : 2 ∣ (Fintype.card I : ℤ)) (hv : ∀ i, v i ≡ c [ZMOD 2]) :
    (∑ i, v i) ≡ 0 [ZMOD 2] := by
  classical
  have hs : ∀ s : Finset I, (∑ i ∈ s, v i) ≡ (∑ _i ∈ s, c) [ZMOD 2] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Int.ModEq]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hv i).add ih
  have h := hs Finset.univ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm c))

theorem commonSupport (v : I → ℤ) (c : ℤ)
    (hm : 2 ∣ (Fintype.card I : ℤ)) (hv : ∀ i, v i ≡ c [ZMOD 2])
    (hc : (∑ i, v i) ≡ c [ZMOD 2]) : ∀ i, v i ≡ 0 [ZMOD 2] :=
  fun i => (hv i).trans (hc.symm.trans (evenRow v c hm hv))

theorem mixedProduct (u v a f U V A F : ℤ)
    (h₁ : u ≡ v [ZMOD 2]) (h₂ : a ≡ f [ZMOD 2])
    (h₃ : U ≡ V [ZMOD 2]) (h₄ : A ≡ F [ZMOD 2]) :
    u*A+a*U+v*F-f*V ≡ 0 [ZMOD 2] := by
  have hx := h₁.mul h₄
  have hy := h₂.mul h₃
  unfold Int.ModEq at *
  omega

theorem projected {R : Type} [Ring R] (T S D : R) :
    (T+S)*D+D*(T+S)+(T-S)*D-D*(T-S) = 2*(T*D+D*S) := by
  noncomm_ring

-- Four block row sums of T, two halves of its column parity vector.
theorem halves (a b c d l r : I → ℤ) (η w : ℤ) (o : I)
    (hm : 2 ∣ (Fintype.card I : ℤ))
    (ha : ∀ i j, a i + a j ≡ 0 [ZMOD 2])
    (hd : ∀ i j, d i + d j ≡ 0 [ZMOD 2])
    (hbc : ∀ i j, b i + c j ≡ w [ZMOD 2])
    (hl : ∀ i, a i + b i ≡ l i + η [ZMOD 2])
    (hr : ∀ i, c i + d i ≡ r i + η [ZMOD 2])
    (he : η ≡ (∑ i, l i) + ∑ i, r i [ZMOD 2]) :
    (∀ i, l i ≡ l o [ZMOD 2]) ∧ (∀ i, r i ≡ r o [ZMOD 2]) ∧ η ≡ 0 [ZMOD 2] := by
  have left : ∀ i, l i ≡ l o [ZMOD 2] := by
    intro i
    have u := ha i o
    have v := hbc i o
    have z := hbc o o
    have p := hl i
    have q := hl o
    unfold Int.ModEq at *
    omega
  have right : ∀ i, r i ≡ r o [ZMOD 2] := by
    intro i
    have u := hd i o
    have v := hbc o i
    have z := hbc o o
    have p := hr i
    have q := hr o
    unfold Int.ModEq at *
    omega
  exact ⟨left, right, he.trans ((evenRow l _ hm left).add (evenRow r _ hm right))⟩

theorem noSplit (b c l r η w : ℤ)
    (hw : w ≡ 0 [ZMOD 2]) (hbc : b+c ≡ w [ZMOD 2])
    (hl : b ≡ l+η [ZMOD 2]) (hr : c ≡ r+η [ZMOD 2]) :
    l ≡ r [ZMOD 2] := by
  unfold Int.ModEq at *
  omega

theorem crossParity (bi bj di dj hi hj : ℤ)
    (hi' : di ≡ hi [ZMOD 2]) (hj' : dj ≡ hj [ZMOD 2])
    (he : bi+bj ≡ hi+hj [ZMOD 2]) : bi+di ≡ bj+dj [ZMOD 2] := by
  unfold Int.ModEq at *
  omega

theorem uniformTile {B : Type} (a f : B → ℤ) (r s : ℤ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (he : ∀ i, 2-a i-f i ≡ 2*(r+s) [ZMOD 4]) :
    (∀ i, f i = a i) ∨ (∀ i, f i = -a i) := by
  by_cases h : (r+s) % 2 = 0
  · left
    intro i
    have u := ha i
    have v := hf i
    have z := he i
    unfold Int.ModEq at z
    omega
  · right
    intro i
    have u := ha i
    have v := hf i
    have z := he i
    unfold Int.ModEq at z
    omega

#print axioms overlap
#print axioms evenRow
#print axioms commonSupport
#print axioms mixedProduct
#print axioms projected
#print axioms halves
#print axioms noSplit
#print axioms crossParity
#print axioms uniformTile
end GeneralTail
