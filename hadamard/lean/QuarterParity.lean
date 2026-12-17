import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace QuarterParity

def sign (x : ℤ) : Prop := x = 1 ∨ x = -1

-- The two first-bit diagonal blocks are B + D, B - D.
-- B = b I + p W and D = d J + r R. Only the three indicated
-- coordinates contribute to their diagonal entries.
theorem tile (b p r : ℤ)
    (h1 : sign (b+p+r)) (h2 : sign (b+p-r))
    (h3 : sign (b-p-r)) (h4 : sign (b-p+r)) :
    b^2+p^2+r^2 = 1 := by
  have sq {x : ℤ} (hx : sign x) : x^2 = 1 := by
    rcases hx with h|h <;> rw [h] <;> decide
  linarith only [sq h1, sq h2, sq h3, sq h4]

variable {I : Type} [Fintype I]

theorem signedParity (w v : I → ℤ) (hw : ∀ i, sign (w i)) :
    (∑ i, w i * v i) % 2 = (∑ i, v i ^ 2) % 2 := by
  have he : ∀ i, w i * v i ≡ v i ^ 2 [ZMOD 2] := by
    intro i
    have h : v i ≡ 0 [ZMOD 2] ∨ v i ≡ 1 [ZMOD 2] := by
      unfold Int.ModEq
      omega
    have hs : w i ≡ 1 [ZMOD 2] := by
      unfold Int.ModEq
      rcases hw i with h|h <;> omega
    rcases h with h|h
    · exact (hs.mul h).trans ((by decide : (1:ℤ)*0 ≡ 0^2 [ZMOD 2]).trans (h.pow 2).symm)
    · exact (hs.mul h).trans ((by decide : (1:ℤ)*1 ≡ 1^2 [ZMOD 2]).trans (h.pow 2).symm)
  classical
  suffices h : ∀ t : Finset I, ∑ i ∈ t, w i * v i ≡ ∑ i ∈ t, v i ^ 2 [ZMOD 2] from
    h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (he j).add ih

-- Restore the missing diagonal of the conference matrix with a +1.
theorem impossibleRow (w c b p r s : I → ℤ) (i : I)
    (hm : 2 ∣ (Fintype.card I : ℤ)) (hw : ∀ j, sign (w j))
    (hc : ∀ j, sign (c j)) (hs : sign (s i))
    (hpart : ∀ j, b j ^ 2 + p j ^ 2 + r j ^ 2 = 1)
    (hb : ∑ j, w j * b j = 0) (hp : ∑ j, w j * p j = 0)
    (hz : ∑ j, w j * s j = 0)
    (hd : (∑ j, w j * r j) + s i = ∑ j, c j * s j) : False := by
  have ht : (∑ j, (b j ^ 2 + p j ^ 2 + r j ^ 2)) = ∑ _ : I, (1 : ℤ) :=
    Finset.sum_congr rfl fun j _ => hpart j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at ht
  have h1 := signedParity w b hw
  have h2 := signedParity w p hw
  have h3 := signedParity w r hw
  have h4 := signedParity w s hw
  have h5 := signedParity c s hc
  rcases hs with hs|hs <;> omega

#print axioms tile
#print axioms signedParity
#print axioms impossibleRow
end QuarterParity
