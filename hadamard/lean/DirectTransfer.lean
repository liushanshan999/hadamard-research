import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
namespace DirectTransfer

theorem recover {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (F : Matrix I I ℤ) (C B : Matrix I J ℤ) (K : Matrix J J ℤ)
    (h : C * K = -(F * B)) (hk : K * Kᵀ = (1724 : ℤ) • (1 : Matrix J J ℤ)) :
    (1724 : ℤ) • C = -(F * B * Kᵀ) := by
  have e := congrArg (fun X : Matrix I J ℤ => X * Kᵀ) h
  dsimp only at e
  rw [Matrix.mul_assoc, hk, Matrix.mul_smul, Matrix.mul_one, Matrix.neg_mul] at e
  exact e

theorem expandRow {J : Type} [Fintype J] (b z : J → ℤ) (w : ℤ)
    (n : Fintype.card J = 431) (weight : ∑ j, b j = 216*w) :
    ∑ j, (1-2*b j)*(1-2*z j) =
      431-2*(∑ j, z j)-432*w+4*(∑ j, b j*z j) := by
  have row (j : J) : (1-2*b j)*(1-2*z j) = 1-2*z j-2*b j+4*(b j*z j) := by ring
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n, weight]
  ring

theorem recoverParity (c a w v : ℤ) (h : 1724*c = -a+432*w-4*v) :
    4 ∣ a ∧ c % 2 = (a / 4 + v) % 2 := by omega

abbrev Bit := ZMod 2

theorem singleColour (a b c d : Bit)
    (h : (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∨
         (a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=1)) :
    a = (a+b)*(a+c) := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp

-- T is the composite of the sign indicator, the requested moment map
-- and a linear test that vanishes on the allowed subspace.
theorem rowTransfer {I J : Type} [Fintype J] [DecidableEq J] (L : Matrix J J Bit)
    (T : Matrix I J Bit) (j₀ : J)
    (rows : T * Lᵀ = 0)
    (gram : ∀ i j, (Lᵀ * L) i j = if i = j₀ ∨ j = j₀ ∨ i = j then 0 else 1)
    (all : ∀ i, ∑ j, T i j = 0)
    (S : Finset J) (odd : (S.card : Bit) = 1)
    (block : ∀ i, ∑ j ∈ S, T i j = 0) :
    T = 0 := by
  classical
  have z : T * (Lᵀ * L) = 0 := by rw [← Matrix.mul_assoc, rows, Matrix.zero_mul]
  ext i j
  have equal (k : J) : T i k = T i j₀ := by
    by_cases hk : k = j₀
    · rw [hk]
    have piece (x : J) : T i x = T i x * (Lᵀ * L) x k +
        (if x = j₀ then T i j₀ else 0) + (if x = k then T i k else 0) := by
      rw [gram]
      by_cases h : x = j₀
      · subst x
        simp [Ne.symm hk]
      by_cases t : x = k
      · subst x
        simp [hk]
      simp [h, hk, t]
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => piece x)
    rw [all, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Matrix.mul_apply, z] at e
    simp only [Matrix.zero_apply, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, zero_add] at e
    have inv (x : Bit) : -x = x := by
      exact (show ∀ y : ZMod 2, -y = y by decide) x
    exact (eq_neg_of_add_eq_zero_left (by rw [add_comm, ← e])).trans (inv _)
  have h := block i
  rw [Finset.sum_congr rfl (fun x _ => equal x), Finset.sum_const, nsmul_eq_mul,
    odd, one_mul] at h
  exact (equal j).trans h

#print axioms recover
#print axioms expandRow
#print axioms recoverParity
#print axioms singleColour
#print axioms rowTransfer
end DirectTransfer
