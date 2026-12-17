import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ProperWalsh

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {K : Type} [DecidableEq K]

-- A bound for every shift forces the string to be close to a uniform value.
theorem constantDistance (d : G → K) (L : ℕ)
    (h : ∀ t : G, (∑ i, if d (i+t) = d i then 0 else 1 : ℕ) ≤ L) :
    ∃ i : G, (∑ j, if d j = d i then 0 else 1 : ℕ) ≤ L := by
  by_contra! hbad
  have low (i : G) : L < (∑ t, if d (i+t) = d i then 0 else 1 : ℕ) := by
    let e : G ≃ G := ⟨(i + ·), (· - i), fun x => by simp, fun x => by simp⟩
    rw [show (∑ t, if d (i+t) = d i then 0 else 1 : ℕ) =
      (∑ j, if d j = d i then 0 else 1 : ℕ) from
      e.sum_comp (fun j => if d j = d i then 0 else (1 : ℕ))]
    exact hbad i
  have totals : (∑ _i : G, L) < ∑ i : G, ∑ t, if d (i+t) = d i then 0 else 1 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => low i)
  rw [Finset.sum_comm (f := fun i t => if d (i+t) = d i then 0 else (1 : ℕ))] at totals
  exact (not_lt_of_ge (Finset.sum_le_sum (fun t _ => h t))) totals

section Diagonal
open Matrix
variable [DecidableEq G] [Field K]

-- The disagreement count is the rank of the difference of the two diagonals.
omit [AddCommGroup G] in
theorem differenceRank (h2 : ∀ x : K, x+x = 0) (d e : G → K) :
    LinearMap.rank (toLin' (diagonal d + diagonal e)) =
      ↑(∑ i, if d i = e i then 0 else 1 : ℕ) := by
  rw [diagonal_add, LinearMap.rank_diagonal, Fintype.card_subtype]
  have bit (x y : K) : x + y ≠ 0 ↔ x ≠ y := by
    rw [ne_eq, add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg.mp (h2 y)]
  rw [Finset.natCast_card_filter]
  simp [bit]

omit [AddCommGroup G] [DecidableEq K] in
theorem sumRank (M N : Matrix G G K) (a b : ℕ)
    (hm : LinearMap.rank (toLin' M) ≤ ↑a)
    (hn : LinearMap.rank (toLin' N) ≤ ↑b) :
    LinearMap.rank (toLin' (M+N)) ≤ ↑(a+b) := by
  rw [map_add, Nat.cast_add]
  exact le_trans (LinearMap.rank_add_le (toLin' M) (toLin' N)) (add_le_add hm hn)

-- The hypothesis is the rank bound after the translated diagonal repairs.
theorem diagonalRepair (h2 : ∀ x : K, x+x = 0) (M : Matrix G G K) (d : G → K)
    (hd : ∀ i, d i = 0 ∨ d i = 1) (k : ℕ)
    (h : ∀ t : G, LinearMap.rank (toLin' (M + diagonal (fun i => d (i+t)))) ≤
      ↑(3*k : ℕ)) :
    ∃ b : K, (b = 0 ∨ b = 1) ∧
      LinearMap.rank (toLin' (M + diagonal (fun _ => b))) ≤ ↑(9*k : ℕ) := by
  have h0 : LinearMap.rank (toLin' (M + diagonal d)) ≤ ↑(3*k : ℕ) := by
    simpa using h 0
  have twice (X : Matrix G G K) : X+X = 0 := by
    ext i j
    exact h2 (X i j)
  have close (t : G) : (∑ i, if d (i+t) = d i then 0 else 1 : ℕ) ≤ 6*k := by
    have hh := sumRank _ _ _ _ (h t) h0
    rw [add_add_add_comm, twice, zero_add, differenceRank h2,
      show 3*k+3*k = 6*k by omega] at hh
    exact Nat.cast_le.mp hh
  obtain ⟨i, hb⟩ := constantDistance d _ close
  have bound : LinearMap.rank (toLin' (diagonal d + diagonal (fun _ => d i))) ≤
      ↑(6*k : ℕ) := by
    rw [differenceRank h2]
    exact Nat.cast_le.mpr hb
  have hh := sumRank _ _ _ _ h0 bound
  rw [← add_assoc, add_assoc M, twice, add_zero, show 3*k+6*k = 9*k by omega] at hh
  exact ⟨d i, hd i, hh⟩

end Diagonal

-- Double count good translates of a basis, before rejecting overlaps.
theorem basisAverage (B : Finset G) (good : G → ℕ) (s : ℕ)
    (h : ∀ t : G, B.card ≤ s + ∑ i ∈ B, good (i+t)) :
    Fintype.card G * B.card ≤ Fintype.card G * s + B.card * ∑ i, good i := by
  have shifted (i : G) : ∑ t, good (i+t) = ∑ j, good j := by
    let e : G ≃ G := ⟨(i + ·), (· - i), fun x => by simp, fun x => by simp⟩
    exact e.sum_comp good
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun t i => good (i+t))] at total
  simpa only [shifted, Finset.sum_const, Finset.card_univ, smul_eq_mul] using total

-- At most half the rows miss the common diagonal value. Each translated
-- row basis has at most 3k rows in the remaining part.
theorem majorityRank (B : Finset G) (miss : G → ℕ) (k : ℕ)
    (h : ∀ t : G, B.card ≤ 3*k + ∑ i ∈ B, miss (i+t))
    (half : 2 * ∑ i, miss i ≤ Fintype.card G) :
    B.card ≤ 6*k := by
  have ha := basisAverage B miss (3*k) h
  have hb := Nat.mul_le_mul_left B.card half
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  nlinarith

theorem rankExponents (r s u j h : ℕ)
    (hs : 19*r ≤ 20*s) (hu : 2*s ≤ r+u) (hr : r = 2*(j*h)) :
    9*r ≤ 10*u ∧ 9*(j*h) ≤ 5*u := by omega

-- The second moment after fixing one row and sampling the second.
omit [Fintype G] in
theorem pairExpansion {Y : Type} (T : Finset G) (S : Finset Y)
    (a c : G → ℝ) (w : Y → ℝ) (phase : G → Y → ℝ)
    (h : ∀ i j, (∑ y ∈ S, w y * phase i y * phase j y) = c (i+j)) :
    (∑ y ∈ S, w y * (∑ i ∈ T, a i * phase i y)^2) =
      ∑ i ∈ T, ∑ j ∈ T, a i * a j * c (i+j) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem exceptionalMass {Y : Type} (S : Finset Y) (w e : Y → ℝ) (z : ℝ)
    (hw : ∀ y ∈ S, 0 ≤ w y) :
    z^2 * (∑ y ∈ S with z^2 ≤ e y ^ 2, w y) ≤ ∑ y ∈ S, w y * e y ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  split
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ‹_› (hw y hy)
  · rw [mul_zero]
    exact mul_nonneg (hw y hy) (sq_nonneg _)

theorem threeSmallBiases (x y z a e : ℝ) (ha : 0 ≤ a) (he : e ≤ a)
    (hx : |x| ≤ a+e) (hy : |y| ≤ a+e) (hz : |z| ≤ a+e) :
    |x*y*z| ≤ 8*a^3 := by
  rw [abs_mul, abs_mul]
  have h : 0 ≤ 2*a := by linarith
  calc
    _ ≤ 2*a*(2*a)*(2*a) :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith) (abs_nonneg y) h)
        (by linarith) (abs_nonneg z) (mul_nonneg h h)
    _ = _ := by ring

theorem highRankSum {I : Type} (S : Finset I) (x y z : I → ℝ) (u : ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ u) :
    (∑ i ∈ S, |x i * y i * z i|)^2 ≤
      u^2 * (∑ i ∈ S, y i ^ 2) * ∑ i ∈ S, z i ^ 2 := by
  have hsum : ∑ i ∈ S, |x i * y i * z i| ≤ u * ∑ i ∈ S, |y i| * |z i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx i hi) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |y i|) (fun i => |z i|)
  simp only [sq_abs] at hcs
  have hh := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => abs_nonneg _)) hsum 2
  rw [mul_pow] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg u))

-- Four even negative-sign counts w on the exact row-sum shell.
theorem rowShell (n a b c d : ℤ) (hn : n % 2 = 1) (hw : (a+b+c+d) % 2 = 0)
    (hs : (n-2*a)^2 + (n-2*b)^2 + (n-2*c)^2 + (n-2*d)^2 = 4*n) :
    ((a*(a-1)+b*(b-1)+c*(c-1)+d*(d-1))/2) % 2 = ((n-1)/2) % 2 := by
  have eq : a*(a-1)+b*(b-1)+c*(c-1)+d*(d-1) = (n-1)*(a+b+c+d-n) := by
    linarith
  have e : (n-1)*(a+b+c+d-n) = (n-1)+4*((n/2)*((a+b+c+d-n-1)/2)) := by
    calc
      _ = (n-1) + (n-1)*(a+b+c+d-n-1) := by ring
      _ = (n-1) + (2*(n/2))*(2*((a+b+c+d-n-1)/2)) := by
        congr 2 <;> omega
      _ = _ := by ring
  rw [eq, e]
  omega

#print axioms constantDistance
#print axioms differenceRank
#print axioms sumRank
#print axioms diagonalRepair
#print axioms basisAverage
#print axioms majorityRank
#print axioms rankExponents
#print axioms pairExpansion
#print axioms exceptionalMass
#print axioms threeSmallBiases
#print axioms highRankSum
#print axioms rowShell
end ProperWalsh
