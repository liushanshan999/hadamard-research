import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace FixedQuartet

def IsSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private lemma signedDifference {x y v : ℤ}
    (hx : IsSign x) (hy : IsSign y) (hv : IsSign v) :
    (x - y) * v ≡ 1 - x * y [ZMOD 4] := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hv with rfl | rfl <;> decide

private lemma sumOfFour (z : Fin 4 → ℤ) (hz : ∀ i, IsSign (z i))
    (hs : (∑ i, z i) ≡ 2 [ZMOD 4]) : ∏ i, z i = -1 := by
  rw [Fin.sum_univ_four] at hs
  rw [Fin.prod_univ_four]
  rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;>
    rcases hz 2 with h2 | h2 <;> rcases hz 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3, Int.ModEq] at hs ⊢

theorem exceptionalParity {I : Type} [Fintype I] (x y v : I → ℤ) (u w : Fin 4 → ℤ)
    (hx : ∀ i, IsSign (x i)) (hy : ∀ i, IsSign (y i)) (hv : ∀ i, IsSign (v i))
    (hu : ∀ i, IsSign (u i)) (hw : ∀ i, IsSign (w i))
    (hcard : 4 ∣ (Fintype.card I : ℤ)) (htwin : ∑ i, x i * y i = 2)
    (horth : (∑ i, (x i - y i) * v i) + ∑ j, u j * w j = 0) :
    (∏ j, u j) = -(∏ j, w j) := by
  classical
  have hsum (s : Finset I) :
      (∑ i ∈ s, (x i - y i) * v i) ≡ (∑ i ∈ s, (1 - x i * y i)) [ZMOD 4] := by
    induction s using Finset.induction_on with
    | empty => simp [Int.ModEq]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (signedDifference (hx i) (hy i) (hv i)).add ih
  have hresidue := hsum Finset.univ
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, htwin] at hresidue
  have hprod : (∏ j, u j * w j) = -1 := by
    apply sumOfFour
    · intro j
      rcases hu j with hj | hj <;> rcases hw j with hk | hk <;> simp [IsSign, hj, hk]
    · unfold Int.ModEq at hresidue ⊢
      omega
  rw [Finset.prod_mul_distrib] at hprod
  have hunit : ((∏ j, w j) * ∏ j, w j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rcases hw j with hj | hj <;> norm_num [hj]
  calc
    (∏ j, u j) = (∏ j, u j) * ((∏ j, w j) * ∏ j, w j) := by rw [hunit, mul_one]
    _ = -(∏ j, w j) := by rw [← mul_assoc, hprod, neg_one_mul]

private lemma transfer {a b c d s : ℤ} (hc : IsSign c) (hd : IsSign d)
    (h : a * b * c * d = s) : a * b = s * (c * d) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> linarith

theorem exceptionalOrth {I J : Type} [Fintype I] [Fintype J]
    (a b c d : I → ℤ) (w x y z : J → ℤ) (s : ℤ)
    (hc : ∀ i, IsSign (c i)) (hd : ∀ i, IsSign (d i))
    (hy : ∀ j, IsSign (y j)) (hz : ∀ j, IsSign (z j))
    (hout : ∀ i, a i * b i * c i * d i = s)
    (hin : ∀ j, w j * x j * y j * z j = -s)
    (horth₁ : (∑ i, a i * b i) + ∑ j, w j * x j = 0)
    (horth₂ : (∑ i, c i * d i) + ∑ j, y j * z j = 0) :
    ∑ j, w j * x j = 0 := by
  have h₁ : (∑ i, a i * b i) = s * ∑ i, c i * d i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => transfer (hc i) (hd i) (hout i)
  have h₂ : (∑ j, w j * x j) = -s * ∑ j, y j * z j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => transfer (hy j) (hz j) (hin j)
  have h₃ := congrArg (fun t => s * t) horth₂
  simp only [mul_add, mul_zero] at h₃
  rw [neg_mul] at h₂
  linarith only [h₁, h₂, h₃, horth₁]

#print axioms exceptionalParity
#print axioms exceptionalOrth
end FixedQuartet
