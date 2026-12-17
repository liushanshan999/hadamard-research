import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace OddShells

variable {G X A : Type} [Fintype G] [Fintype X]

-- All projections have the same total weight. Average their geometric means.
theorem projectionMean [Nonempty G] (W : X → G → ℝ) (s : ℝ)
    (hw : ∀ x t, 0 ≤ W x t) (hs : ∀ t, ∑ x, W x t = s) :
    (∑ x, (∏ t, W x t) ^ (Fintype.card G : ℝ)⁻¹) ≤ s := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hwts : ∑ _ : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  calc
    _ ≤ ∑ x, ∑ t, (Fintype.card G : ℝ)⁻¹ * W x t := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Real.finset_prod_rpow _ _ (fun t _ => hw x t)]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ _ (W x)
        (fun _ _ => by positivity) hwts (fun t _ => hw x t)
    _ = s := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hs]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul]

section Information
variable [AddCommGroup G] {d : ℕ}

-- Across all shifts each coordinate occurs d times.
theorem shiftProduct (b : Fin d → G) (hd : 0 < d) (f : G → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    (∏ t, ∏ i, f (b i+t) ^ ((Fintype.card G : ℝ) / d)) ^
      (Fintype.card G : ℝ)⁻¹ = ∏ j, f j := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hh : 0 ≤ ∏ j, f j := Finset.prod_nonneg (fun j _ => hf j)
  have shifted (i : Fin d) :
      (∏ t, f (b i+t) ^ ((Fintype.card G : ℝ) / d)) =
      (∏ j, f j) ^ ((Fintype.card G : ℝ) / d) := by
    let e : G ≃ G := ⟨(b i + ·), (· - b i), fun x => by simp, fun x => by simp⟩
    rw [Real.finset_prod_rpow _ _ (fun t _ => hf (b i+t))]
    exact congrArg (fun x : ℝ => x ^ ((Fintype.card G : ℝ) / d)) (e.prod_comp f)
  rw [Finset.prod_comm]
  simp_rw [shifted]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hh,
    div_mul_cancel₀ _ hd', ← Real.rpow_mul hh, mul_inv_cancel₀ hn, Real.rpow_one]

-- The information sets b+t are assumed to project bijectively onto all words.
theorem informationBound [Fintype A] (code : X → G → A) (b : Fin d → G)
    (hd : 0 < d) (hp : ∀ t : G, Function.Bijective (fun x i => code x (b i+t)))
    (v : A → ℝ) (hv : ∀ a, 0 ≤ v a) :
    (∑ x, ∏ j, v (code x j)) ≤ (∑ a, v a ^ ((Fintype.card G : ℝ) / d)) ^ d := by
  let p := (Fintype.card G : ℝ) / d
  let W := fun x t => ∏ i, v (code x (b i+t)) ^ p
  have hw (x : X) (t : G) : 0 ≤ W x t :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hv _) _)
  have hs (t : G) : (∑ x, W x t) = (∑ a, v a ^ p) ^ d := by
    let e : X ≃ (Fin d → A) := Equiv.ofBijective _ (hp t)
    calc
      _ = ∑ y : Fin d → A, ∏ i, v (y i) ^ p :=
        e.sum_comp (fun y => ∏ i, v (y i) ^ p)
      _ = ∏ _ : Fin d, ∑ a, v a ^ p :=
        (Fintype.prod_sum (κ := fun _ : Fin d => A) (fun _ a => v a ^ p)).symm
      _ = _ := by simp
  have cover (x : X) :
      (∏ t, W x t) ^ (Fintype.card G : ℝ)⁻¹ = ∏ j, v (code x j) :=
    shiftProduct b hd (fun j => v (code x j)) (fun j => hv _)
  have bound := projectionMean W _ hw hs
  simp_rw [cover] at bound
  exact bound

-- A shift preserving the phase and negating the Walsh character kills its sum.
theorem walshVanish (f chi : G → ℝ) (a : G)
    (hf : ∀ x, f (a+x) = f x) (hc : ∀ x, chi (a+x) = -chi x) :
    (∑ x, f x * chi x) = 0 := by
  let e : G ≃ G := ⟨(a + ·), (· - a), fun x => by simp, fun x => by simp⟩
  have h : (∑ x, f (a+x) * chi (a+x)) = ∑ x, f x * chi x :=
    e.sum_comp (fun x => f x * chi x)
  simp_rw [hf, hc, mul_neg, Finset.sum_neg_distrib] at h
  linarith

end Information

-- For large ranks the code bound and the disjoint-minor bound overlap.
theorem highRank (n r : ℝ) :
    n / 14 ≤ max ((n - r) / 2) (r / 12) := by
  rcases le_total (6 * n) (7 * r) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem lowRank (n d t : ℝ) (hn : n = 863 * t ^ 2) (ht : 1 ≤ t) (hd : 0 < d) :
    65 * t ≤ (d - 1) / 2 + 6 * (n / (2 * d) - 1) := by
  have h : 143 * t - d ≤ 12 * (n / (2 * d)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * d)]
    nlinarith [sq_nonneg (2 * d - 143 * t), sq_nonneg t]
  linarith

theorem uniformError :
    (4 : ℝ) * 4 * 64 * 863 * 30 * 40 / 2^60 < 1 / 10^9 := by
  norm_num

theorem relativeError (halfShell free : ℝ) (hf : 3/8 ≤ free)
    (he : |halfShell - free| < 1/10^9) : |halfShell / free - 1| < 3/10^9 := by
  have hp : 0 < free := by linarith
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  linarith

#print axioms projectionMean
#print axioms shiftProduct
#print axioms informationBound
#print axioms walshVanish
#print axioms highRank
#print axioms lowRank
#print axioms uniformError
#print axioms relativeError
end OddShells
