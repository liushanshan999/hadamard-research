import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace DirectHalf

abbrev Bit := ZMod 2

theorem signCarry (v a l : ℤ) (hv : v = 1 ∨ v = -1)
    (h : (431*v) % 8 = (431+2*a-2*l) % 8) :
    (l / 2) % 2 = (a / 2 + (1+a%2)*(l%2)) % 2 := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hv with rfl | rfl <;> rcases ha with ha | ha <;> rw [ha] <;> omega

theorem pairProduct (x y : Bit) (f g : Fin 4 → Bit) :
    (∑ i, (f i * g i + (f i + x) * (g i + y))) =
      x * (∑ i, g i) + y * (∑ i, f i) := by
  have two : (2 : Bit) = 0 := by decide
  have part (i : Fin 4) : f i * g i + (f i + x) * (g i + y) =
      x * g i + y * f i + x*y := by
    calc
      _ = x * g i + y * f i + x*y + 2 * (f i * g i) := by ring
      _ = _ := by rw [two, zero_mul, add_zero]
  have four : (4 : Bit) = 0 := by decide
  simp only [part, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, four, zero_mul, mul_zero,
    add_zero]

theorem halfWeight (x a b c d : ℤ) (hx : x = 0 ∨ x = 1) :
    ((a+b+c+d + (a+x-2*a*x) + (b+x-2*b*x) + (c+x-2*c*x) + (d+x-2*d*x)) / 2) % 2 =
    ((1-x)*(a+b+c+d)) % 2 := by
  rcases hx with rfl | rfl <;> omega

theorem carryEliminate (w h u k x o : Bit)
    (e : h + u + (x*w + k) = (x + o)*w) : h + o*w = u + k := by
  have twice (v : Bit) : v + v = 0 := by
    rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]
  calc
    _ = h + (x + o)*w + x*w := by
      rw [add_mul, add_comm (x*w), ← add_assoc, add_assoc, twice, add_zero]
    _ = _ := by
      rw [← e]
      calc
        _ = (u+k) + (h+h) + (x*w+x*w) := by ring
        _ = _ := by rw [twice, twice, add_zero, add_zero]

theorem signProduct (v w l m a : ℤ)
    (hv : v = 1 ∨ v = -1) (hw : w = 1 ∨ w = -1)
    (hl : (431*v)%4 = (a - 2*l)%4) (hm : (431*w)%4 = (a - 2*m)%4)
    (same : l % 2 = m % 2) : v*w = 1 := by
  have eq : (2*l) % 4 = (2*m) % 4 := by
    change (2*l) % (2*2) = (2*m) % (2*2)
    rw [Int.mul_emod_mul_of_pos _ _ (by decide : (0 : ℤ) < 2),
      Int.mul_emod_mul_of_pos _ _ (by decide : (0 : ℤ) < 2), same]
  rw [Int.sub_emod, eq, ← Int.sub_emod, ← hm] at hl
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · decide
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · decide

theorem repeatedRowImpossible {I : Type} [Fintype I] (v w l m a : I → ℤ)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hl : ∀ i, (431*v i)%4 = (a i - 2*l i)%4)
    (hm : ∀ i, (431*w i)%4 = (a i - 2*m i)%4)
    (same : ∀ i, l i % 2 = m i % 2)
    (gram : ∑ i, v i * w i = -4) : False := by
  have prod (i : I) : v i * w i = 1 :=
    signProduct _ _ _ _ _ (hv i) (hw i) (hl i) (hm i) (same i)
  simp only [prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at gram
  omega

#print axioms signCarry
#print axioms pairProduct
#print axioms halfWeight
#print axioms carryEliminate
#print axioms signProduct
#print axioms repeatedRowImpossible
end DirectHalf
