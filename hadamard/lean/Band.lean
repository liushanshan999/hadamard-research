import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
namespace Band

-- Clear a common odd denominator before comparing two pairs of signs.
theorem synchronize {d x y u v : ℤ} (hd : d ≡ 1 [ZMOD 2])
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (he : d*(x-y) ≡ d*(u-v) [ZMOD 4]) : x*y = u*v := by
  unfold Int.ModEq at hd he
  rcases hx with h|h <;> rcases hy with k|k <;> rcases hu with l|l <;>
    rcases hv with r|r <;> rw [h,k,l,r] at he ⊢ <;> norm_num at he ⊢ <;> omega

-- The slope is represented as twice its value. Distinct outputs cannot
-- be less than one unit apart before this scaling.
theorem separated {a x y u v : ℤ}
    (ha : a = -4 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4)
    (hy : y = 1 ∨ y = -1) (hv : v = 1 ∨ v = -1)
    (hl : -2 < (2*x-a*y)-(2*u-a*v)) (hr : (2*x-a*y)-(2*u-a*v) < 2) :
    2*x-a*y = 2*u-a*v := by
  rcases ha with h|h|h|h|h|h|h <;> rw [h] at hl hr ⊢ <;> omega

-- Orthogonality excludes a common correction at every band.
theorem noParallel {I : Type} [Fintype I] (T D : Matrix I I ℚ)
    (v : I → ℚ) (b : I) (s : ℚ)
    (hi : ∀ w, Dᵀ *ᵥ w = 0 → w = 0)
    (ho : (Dᵀ *ᵥ v) ⬝ᵥ (Tᵀ *ᵥ v) = 0)
    (hb : (Tᵀ *ᵥ v) b = 1)
    (he : ∀ i, (Dᵀ *ᵥ v) i = s * (Tᵀ *ᵥ v) i) : False := by
  have ht : 0 < (Tᵀ *ᵥ v) ⬝ᵥ (Tᵀ *ᵥ v) :=
    Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨b, Finset.mem_univ b, by rw [hb]; norm_num⟩
  have hm : Dᵀ *ᵥ v = s • (Tᵀ *ᵥ v) := funext he
  rw [hm, smul_dotProduct, smul_eq_mul] at ho
  have hs := (mul_eq_zero.mp ho).resolve_right ht.ne'
  rw [hs, zero_smul] at hm
  rw [hi v hm, mulVec_zero, Pi.zero_apply] at hb
  exact zero_ne_one hb

-- A common quadratic-form error smaller than the diagonal forces
-- both coefficient vectors to vanish.
theorem gramMargin {p a c e x y : ℚ}
    (hs : c+e < p-a) (he : 0 ≤ e)
    (h : (p-a)*(x^2+y^2) ≤ c*(x^2+y^2)+2*e*x*y) :
    x = 0 ∧ y = 0 := by
  have h0 : x^2+y^2 ≤ 0 := by
    by_contra! hp
    linarith only [h, mul_lt_mul_of_pos_right hs hp,
      mul_nonneg he (sq_nonneg (x-y))]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

theorem energyEnd {p e loss : ℤ} (hp : 0 < p) (he : 0 < e)
    (hb : p*(e-1) ≤ loss) (hl : loss < p) : e = 1 := by
  by_contra hn
  have h : 1 ≤ e-1 := by omega
  linarith only [hb,hl,mul_le_mul_of_nonneg_left h hp.le]

#print axioms synchronize
#print axioms separated
#print axioms noParallel
#print axioms gramMargin
#print axioms energyEnd
end Band
