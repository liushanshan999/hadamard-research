import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
namespace Frequency

variable {I : Type} [Fintype I]

-- Only one odd entry per diagonal tile is needed after integral decomposition.
theorem sumParity (a b : I → ℤ) (h : ∀ i, a i ≡ b i [ZMOD 2]) :
    (∑ i, a i) ≡ (∑ i, b i) [ZMOD 2] := by
  classical
  suffices h' : ∀ s : Finset I, ∑ i ∈ s, a i ≡ ∑ i ∈ s, b i [ZMOD 2] from h' _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

theorem oddRow (w c b p r s : I → ℤ) (i : I)
    (hm : 2 ∣ (Fintype.card I : ℤ))
    (hw : ∀ j, w j ≡ 1 [ZMOD 2]) (hc : ∀ j, c j ≡ 1 [ZMOD 2])
    (hs : s i ≡ 1 [ZMOD 2]) (ht : ∀ j, b j + p j + r j ≡ 1 [ZMOD 2])
    (hb : ∑ j, w j * b j = 0) (hp : ∑ j, w j * p j = 0)
    (hz : ∑ j, w j * s j = 0)
    (hd : (∑ j, w j * r j) + s i = ∑ j, c j * s j) : False := by
  have h1 := sumParity (fun j => w j * (b j + p j + r j)) (fun _ => 1)
    (fun j => by simpa using (hw j).mul (ht j))
  have h2 := sumParity (fun j => c j * s j) (fun j => w j * s j)
    (fun j => ((hc j).trans (hw j).symm).mul_right _)
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hb, hp, zero_add] at h1
  change (∑ j, c j * s j) ≡ (∑ j, w j * s j) [ZMOD 2] at h2
  rw [← hd, hz] at h2
  unfold Int.ModEq at h1 h2 hs
  omega

-- Input: a representation by four squares. Output: four consecutive binary weights.
theorem binaryWeights (a b c d t n : ℤ) (hn : a^2 + b^2 + c^2 + d^2 = n) :
    8*(t*a)^2 + 4*(t*(c+d))^2 + 2*(2*t*b)^2 + (2*t*(c-d))^2 = 8*t^2*n := by
  rw [← hn]
  ring

theorem ticketBound (a b c d n v : ℤ)
    (hn : 8*a^2 + 4*b^2 + 2*c^2 + d^2 = 8*v*n)
    (hv : 15*v ≤ n) (hpos : 0 ≤ n) : a+b+c+d ≤ n := by
  let s := a+b+c+d
  have he : 8*(15*a-s)^2 + 4*(15*b-2*s)^2 + 2*(15*c-4*s)^2 + (15*d-8*s)^2 =
      15*(15*(8*a^2+4*b^2+2*c^2+d^2)-8*s^2) := by
    dsimp [s]
    ring
  rw [hn] at he
  change s ≤ n
  have hb : s^2 ≤ n^2 := by
    nlinarith only [he, sq_nonneg (15*a-s), sq_nonneg (15*b-2*s),
      sq_nonneg (15*c-4*s), sq_nonneg (15*d-8*s), mul_le_mul_of_nonneg_right hv hpos]
  nlinarith

theorem noDiagonal (x u y₀ y₁ Y : ℤ)
    (ht : 2*u+2*x = y₀+y₁+2*Y) (h0 : 0 ≤ y₀) (h1 : y₀ ≤ y₁)
    (h2 : y₁ ≤ u) (hx : x ≤ Y) :
    let a := u-y₁
    let b := Y-x-a
    0 ≤ y₀ ∧ 0 ≤ Y-x ∧ 0 ≤ a ∧ 0 ≤ b ∧ y₁+a = u ∧ y₀+b+(Y-x) = u ∧
    x+a+b = Y ∧ x+(Y-x) = Y := by
  dsimp
  omega

-- A pair of dense mates can have a sparse sum.
theorem liftPair (A B : Matrix I I ℤ) (hab : A * Bᵀ = -(B * Aᵀ)) :
    (A+B)+(A-B) = A+A ∧
    (A+B)*(A+B)ᵀ = A*Aᵀ + B*Bᵀ ∧ (A-B)*(A-B)ᵀ = A*Aᵀ + B*Bᵀ := by
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, hab]
  exact ⟨by abel, by abel, by abel⟩

theorem jointGram {R : Type} [CommRing R] (T M H : Matrix I I R)
    (ht : T*Mᵀ = M*Tᵀ) (hh : T*Hᵀ = H*Tᵀ) (hm : M*Hᵀ = -(H*Mᵀ)) :
    T*(M+H)ᵀ = (M+H)*Tᵀ ∧
    T*Tᵀ + (M+H)*(M+H)ᵀ = T*Tᵀ + M*Mᵀ + H*Hᵀ := by
  simp only [transpose_add, add_mul, mul_add, ht, hh, hm]
  exact ⟨trivial, by abel⟩

theorem contrast {R : Type} [CommRing R] (K p u x y : R) (hu : u^2 = p) :
    4^2*(2*K*y + u^2*(2*K*x)) = 32*K*(y+p*x) := by
  rw [hu]
  ring

theorem line (K p z y : ℤ) :
    4^2*(2*K*y + p^2*(2*K*z)) = 32*K*(y+p^2*z) := by ring

#print axioms sumParity
#print axioms oddRow
#print axioms binaryWeights
#print axioms ticketBound
#print axioms noDiagonal
#print axioms liftPair
#print axioms jointGram
#print axioms contrast
#print axioms line
end Frequency
