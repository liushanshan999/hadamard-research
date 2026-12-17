import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix

namespace TwoDirections

variable {I J B : Type} [Fintype I] [Fintype J]

def Sign (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem allSigns {x : J → ℤ} (hx : ∀ j, Sign (x j)) :
    x ⬝ᵥ x = (Fintype.card J : ℤ) := by
  have h : ∀ j, x j * x j = 1 := by
    intro j
    rcases hx j with h|h <;> rw [h] <;> norm_num
  simp [dotProduct, h]

theorem sumCongr {f g : J → ℤ} {m : ℤ} (h : ∀ j, f j ≡ g j [ZMOD m]) :
    ∑ j, f j ≡ ∑ j, g j [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => (h i).dvd

omit [Fintype I] in
theorem rowCongr (A : Matrix I J ℤ) (x : J → ℤ) (hA : ∀ i j, Sign (A i j))
    (hx : ∀ j, Sign (x j))
    (ho : ∀ i i', i ≠ i' → A i ⬝ᵥ A i' = 0)
    (hd : (Fintype.card J : ℤ) ≡ 0 [ZMOD 4]) (i i' : I) :
    (A *ᵥ x) i ≡ (A *ᵥ x) i' [ZMOD 4] := by
  by_cases he : i = i'
  · rw [he]
  have hc : ∀ j, (A i j - A i' j) * x j ≡
      (A i j - A i' j) * A i j [ZMOD 4] := by
    intro j
    rcases hA i j with h|h <;> rcases hA i' j with k|k <;>
      rcases hx j with e|e <;> rw [h,k,e] <;> decide
  have h := sumCongr hc
  change (A i - A i') ⬝ᵥ x ≡ (A i - A i') ⬝ᵥ A i [ZMOD 4] at h
  rw [sub_dotProduct, sub_dotProduct, allSigns (hA i), ho i' i (Ne.symm he), sub_zero] at h
  change A i ⬝ᵥ x ≡ A i' ⬝ᵥ x [ZMOD 4]
  have hh := h.trans hd
  unfold Int.ModEq at *
  omega

theorem fixedParity (C : Matrix I I ℤ) (u : I → ℤ) (a : ℤ)
    (ha : a ≡ 1 [ZMOD 2])
    (hc : ∀ z, Cᵀ *ᵥ (C *ᵥ z) = a • z)
    (hn : ∀ i, Cᵀ i ⬝ᵥ Cᵀ i = a)
    (hh : ∀ i j, (C *ᵥ u) i ≡ (C *ᵥ u) j [ZMOD 2]) (i j : I) :
    u i ≡ u j [ZMOD 2] := by
  let r := (C *ᵥ u) j
  have h : ∀ b, u b ≡ r [ZMOD 2] := by
    intro b
    have he : ∀ l, Cᵀ b l * (C *ᵥ u) l ≡ Cᵀ b l * Cᵀ b l * r [ZMOD 2] := by
      intro l
      have hs : Cᵀ b l ≡ Cᵀ b l * Cᵀ b l [ZMOD 2] := by
        unfold Int.ModEq
        rw [Int.mul_emod]
        have h2 : Cᵀ b l % 2 = 0 ∨ Cᵀ b l % 2 = 1 := by omega
        rcases h2 with hl|hl <;> rw [hl] <;> decide
      exact hs.mul (hh l j)
    have hv := sumCongr he
    rw [← Finset.sum_mul] at hv
    change (Cᵀ *ᵥ (C *ᵥ u)) b ≡ (Cᵀ b ⬝ᵥ Cᵀ b) * r [ZMOD 2] at hv
    rw [hc, hn, Pi.smul_apply, smul_eq_mul] at hv
    simpa only [one_mul] using ((ha.mul_right (u b)).symm.trans hv).trans (ha.mul_right r)
  exact (h i).trans (h j).symm

theorem energy (A : Matrix I J ℤ) (x : J → ℤ) (hx : ∀ j, Sign (x j))
    (hs : 0 < (Fintype.card J : ℤ))
    (hA : ∀ z, A *ᵥ (Aᵀ *ᵥ z) = (Fintype.card J : ℤ) • z) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (Fintype.card J : ℤ)^2 := by
  let s : ℤ := Fintype.card J
  let y := A *ᵥ x
  let v := Aᵀ *ᵥ y
  have he : y ⬝ᵥ y = v ⬝ᵥ x := by
    change y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x
    rw [dotProduct_mulVec, mulVec_transpose]
  have hv : v ⬝ᵥ v = s * (y ⬝ᵥ y) := by
    change (Aᵀ *ᵥ y) ⬝ᵥ v = _
    rw [mulVec_transpose, ← dotProduct_mulVec]
    change y ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ y)) = _
    rw [hA, dotProduct_smul, smul_eq_mul]
  have hb : 0 ≤ (s • x - v) ⬝ᵥ (s • x - v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, allSigns hx,
    dotProduct_comm x v, ← he, hv] at hb
  simp only [smul_eq_mul] at hb
  change y ⬝ᵥ y ≤ s^2
  apply le_of_mul_le_mul_left _ hs
  change 0 ≤ s * (s * s) - s * (y ⬝ᵥ y) - (s * (y ⬝ᵥ y) - s * (y ⬝ᵥ y)) at hb
  linarith

def mode (u v : I → ℤ) : I × Bool × B → ℤ :=
  fun p => if p.2.1 then u p.1 + v p.1 else u p.1 - v p.1

structure Channel (A : Matrix I J ℤ) (C : Matrix I I ℤ) (a : ℤ) : Prop where
  signs : ∀ i j, Sign (A i j)
  rows : ∀ z, A *ᵥ (Aᵀ *ᵥ z) = (Fintype.card J : ℤ) • z
  orth : ∀ i j, i ≠ j → A i ⬝ᵥ A j = 0
  width : (Fintype.card J : ℤ) ≡ 0 [ZMOD 4]
  pos : 0 < (Fintype.card J : ℤ)
  odd : a ≡ 1 [ZMOD 2]
  gram : ∀ z, Cᵀ *ᵥ (C *ᵥ z) = a • z
  gramRows : ∀ z, C *ᵥ (Cᵀ *ᵥ z) = a • z
  large : (Fintype.card J : ℤ)^2 < 4 * a * (Fintype.card I : ℤ)

theorem channelParity {A : Matrix I J ℤ} {C : Matrix I I ℤ} {a : ℤ}
    (h : Channel A C a) (x : J → ℤ) (hx : ∀ j, Sign (x j))
    (u : I → ℤ) (hu : ∀ i, (A *ᵥ x) i + 2 * (C *ᵥ u) i = 0) :
    (∀ i j, u i ≡ u j [ZMOD 2]) ∧ ¬ (∀ i, Sign (u i)) := by
  classical
  have hn : ∀ i, Cᵀ i ⬝ᵥ Cᵀ i = a := by
    intro i
    have he := congrFun (h.gram (Pi.single i 1)) i
    rw [mulVec_single_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at he
    exact he
  constructor
  · apply fixedParity C u a h.odd h.gram hn
    intro i j
    have he := rowCongr A x h.signs hx h.orth h.width i j
    have hi := hu i
    have hj := hu j
    unfold Int.ModEq at *
    omega
  · intro hs
    have hy : A *ᵥ x = (-2 : ℤ) • (C *ᵥ u) := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      linarith only [hu i]
    have he : (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = a * (Fintype.card I : ℤ) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h.gram, smul_dotProduct,
          allSigns hs, smul_eq_mul]
    have hb := energy A x hx h.pos h.rows
    rw [hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, he] at hb
    linarith only [hb,h.large]

variable [Fintype B] [Nonempty B]
variable {K : Type} [Fintype K]

theorem noExtraRow
    (S : Matrix (I × Bool × B) (I × Bool × B) ℤ)
    (A : Matrix I J ℤ) (D : Matrix I K ℤ) (C E : Matrix I I ℤ) (a b : ℤ)
    (h0 : Channel A C a) (h1 : Channel D E b)
    (hinj : Function.Injective S.mulVec)
    (hact : ∀ u v : I → ℤ, S *ᵥ (mode u v) =
      mode ((2 : ℤ) • (C *ᵥ u)) ((2 : ℤ) • (E *ᵥ v)))
    (x : I × Bool × B → ℤ) (y : J → ℤ) (z : K → ℤ)
    (hx : ∀ i, Sign (x i)) (hy : ∀ j, Sign (y j)) (hz : ∀ k, Sign (z k)) :
    S *ᵥ x + mode (A *ᵥ y) (D *ᵥ z) ≠ 0 := by
  intro hor
  classical
  let r := Classical.arbitrary B
  have ha := h0.gramRows (A *ᵥ y)
  have hb := h1.gramRows (D *ᵥ z)
  let U := (-2*b) • (Cᵀ *ᵥ (A *ᵥ y))
  let V := (-2*a) • (Eᵀ *ᵥ (D *ᵥ z))
  let c := 4*a*b
  have hc : c ≠ 0 := by
    have ha' := h0.odd
    have hb' := h1.odd
    unfold Int.ModEq at ha' hb'
    exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)
  have heq : c • x = mode U V := by
    apply hinj
    rw [mulVec_smul, eq_neg_of_add_eq_zero_left hor, hact]
    dsimp only [U,V]
    rw [mulVec_smul, mulVec_smul, ha, hb]
    funext ⟨i,w,l⟩
    cases w <;> simp [mode,c] <;> ring
  have same : ∀ i w l, x (i,w,l) = x (i,w,r) := by
    intro i w l
    apply mul_left_cancel₀ hc
    exact (congrFun heq (i,w,l)).trans (congrFun heq (i,w,r)).symm
  let u : I → ℤ := fun i => (x (i,true,r) + x (i,false,r)) / 2
  let v : I → ℤ := fun i => (x (i,true,r) - x (i,false,r)) / 2
  have hcases : ∀ i, (Sign (u i) ∧ v i = 0) ∨ (u i = 0 ∧ Sign (v i)) := by
    intro i
    dsimp only [u,v]
    rcases hx (i,true,r) with h|h <;> rcases hx (i,false,r) with k|k <;>
      rw [h,k] <;> unfold Sign <;> decide
  have hx' : x = mode u v := by
    funext ⟨i,w,l⟩
    rw [same]
    cases w <;> simp only [mode,u,v,if_true,Bool.false_eq_true,if_false] <;>
      rcases hx (i,true,r) with h|h <;> rcases hx (i,false,r) with k|k <;>
      rw [h,k] <;> decide
  rw [hx',hact] at hor
  have hpair : ∀ i, (A *ᵥ y) i + 2 * (C *ᵥ u) i = 0 ∧
      (D *ᵥ z) i + 2 * (E *ᵥ v) i = 0 := by
    intro i
    have hp := congrFun hor (i,true,r)
    have hm := congrFun hor (i,false,r)
    simp [mode] at hp hm
    omega
  obtain ⟨hu,hnu⟩ := channelParity h0 y hy u fun i => (hpair i).1
  have hnv := (channelParity h1 z hz v fun i => (hpair i).2).2
  apply hnv
  intro i
  rcases hcases i with h|h
  · exfalso
    apply hnu
    intro j
    rcases hcases j with e|e
    · exact e.1
    have hm := hu i j
    unfold Int.ModEq at hm
    rcases h.1 with h'|h' <;> omega
  exact h.2

section Exchange

variable {L : Type} [Fintype L]

-- Work with the unnormalised inner products. This avoids division and uses
-- the two differing coordinates of an individual replacement as a witness.
theorem differenceCost (F : Matrix I J ℤ) (x : J → ℤ)
    (hF : ∀ i j, Sign (F i j)) (hx : ∀ j, Sign (x j))
    (j k : J) (hne : x j ≠ x k)
    (he : (Fᵀ *ᵥ (F *ᵥ x)) j - (Fᵀ *ᵥ (F *ᵥ x)) k =
      (Fintype.card J : ℤ) * (x j - x k)) :
    (Fintype.card J : ℤ)^2 ≤ (Fintype.card I : ℤ) * ∑ i, (F i ⬝ᵥ x)^2 := by
  have hd : (x j - x k)^2 = 4 := by
    rcases hx j with hj|hj <;> rcases hx k with hk|hk <;>
      rw [hj,hk] at hne ⊢ <;> first | exact False.elim (hne rfl) | norm_num
  have hb : ∑ i, (F i j - F i k)^2 ≤ 4 * (Fintype.card I : ℤ) := by
    calc
      _ ≤ ∑ _i : I, (4 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        rcases hF i j with hj|hj <;> rcases hF i k with hk|hk <;>
          rw [hj,hk] <;> norm_num
      _ = _ := by simp [mul_comm]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => F i j - F i k) (fun i => F i ⬝ᵥ x)
  have he' : ∑ i, (F i j - F i k) * (F i ⬝ᵥ x) =
      (Fintype.card J : ℤ) * (x j - x k) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact he
  rw [he',mul_pow,hd] at cs
  have hn : 0 ≤ ∑ i, (F i ⬝ᵥ x)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith only [cs, mul_le_mul_of_nonneg_right hb hn]

theorem exchangeBound (F : Matrix I J ℤ) (Z : Matrix L J ℤ)
    (hF : ∀ i j, Sign (F i j)) (hZ : ∀ l j, Sign (Z l j))
    (hn : 0 < (Fintype.card J : ℤ))
    (ho : ∀ z, Z *ᵥ (Zᵀ *ᵥ z) = (Fintype.card J : ℤ) • z)
    (hw : ∀ l, ∃ j k, Z l j ≠ Z l k ∧
      (Fᵀ *ᵥ (F *ᵥ Z l)) j - (Fᵀ *ᵥ (F *ᵥ Z l)) k =
        (Fintype.card J : ℤ) * (Z l j - Z l k)) :
    (Fintype.card L : ℤ) ≤ (Fintype.card I : ℤ)^2 := by
  have hu : ∀ i, ∑ l, (F i ⬝ᵥ Z l)^2 ≤ (Fintype.card J : ℤ)^2 := by
    intro i
    have h := energy Z (F i) (hF i) hn ho
    rw [sq] at h
    simp_rw [dotProduct_comm (F i), sq]
    exact h
  have hl : ∀ l, (Fintype.card J : ℤ)^2 ≤
      (Fintype.card I : ℤ) * ∑ i, (F i ⬝ᵥ Z l)^2 := by
    intro l
    obtain ⟨j,k,hne,he⟩ := hw l
    exact differenceCost F (Z l) hF (hZ l) j k hne he
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card J : ℤ)^2 by nlinarith)
  calc
    _ = ∑ _l : L, (Fintype.card J : ℤ)^2 := by simp
    _ ≤ ∑ l, (Fintype.card I : ℤ) * ∑ i, (F i ⬝ᵥ Z l)^2 :=
      Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card I : ℤ) * ∑ i, ∑ l, (F i ⬝ᵥ Z l)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card I : ℤ) * ∑ _i : I, (Fintype.card J : ℤ)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hu i) (by omega)
    _ = _ := by simp; ring

end Exchange

#print axioms allSigns
#print axioms sumCongr
#print axioms rowCongr
#print axioms fixedParity
#print axioms energy
#print axioms channelParity
#print axioms noExtraRow
#print axioms differenceCost
#print axioms exchangeBound

end TwoDirections
