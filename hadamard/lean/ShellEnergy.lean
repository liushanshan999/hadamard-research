import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ShellEnergy

-- Parent and central child after division by p^(k-1) in the projector.
theorem centralConstraint (p b c x y s : ℤ) (hp : 1 < p)
    (hs : b = s*(x-y) + c) (he : p*c-b = s*(p*y-x)) :
    c = s*y ∧ b = s*x := by
  have hz : (p-1)*(c-s*y) = 0 := by linarith
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by omega))
  exact ⟨hc, by rw [hs, hc]; ring⟩

theorem centralStep (x y s t : ℤ) (h : y ≠ 0 → s = t) :
    s*(x-y) + t*y = s*x := by
  by_cases hy : y = 0
  · rw [hy]; ring
  · rw [h hy]; ring

-- From leaves to the root, a constrained level contributes one more p.
theorem treeDivisibility (p : ℤ) (a : ℕ) (sums : ℕ → ℤ → Prop) (cost : ℕ → ℕ)
    (base : cost a = 0)
    (step : ∀ j < a, ∀ x, sums j x →
      (cost j = cost (j+1) + 1 ∧ ∃ y, sums (j+1) y ∧ x = p*y) ∨
      (cost j = cost (j+1) ∧ ∃ l : Finset ℕ, ∃ f : ℕ → ℤ,
        (∀ i ∈ l, sums (j+1) (f i)) ∧ x = ∑ i ∈ l, f i)) :
    ∀ j ≤ a, ∀ x, sums j x → p^(cost j) ∣ x := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [base]
  | of_succ j hj ih =>
    intro x hx
    rcases step j hj x hx with ⟨hc, y, hy, rfl⟩ | ⟨hc, l, f, hf, rfl⟩
    · rw [hc, pow_succ']
      exact mul_dvd_mul_left p (ih y hy)
    · rw [hc]
      exact Finset.dvd_sum fun i hi => ih _ (hf i hi)

theorem classEnergy (p : ℤ) (m : ℕ) (l : Finset ℕ) (f : ℕ → ℤ)
    (hd : ∀ i ∈ l, p^m ∣ f i) (hn : ∀ i ∈ l, f i ≠ 0) :
    (l.card : ℤ)*p^(2*m) ≤ ∑ i ∈ l, (f i)^2 := by
  rw [show (l.card : ℤ)*p^(2*m) = ∑ _i ∈ l, p^(2*m) by simp]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨k,hk⟩ := hd i hi
  have hne : k ≠ 0 := fun h => hn i hi (by rw [hk,h,mul_zero])
  have hsq : 1 ≤ k^2 := by
    have := sq_pos_of_ne_zero hne
    omega
  rw [hk, mul_pow, mul_comm 2 m, pow_mul]
  exact le_mul_of_one_le_right (sq_nonneg _) hsq

theorem strictExponent (p a b : ℕ) (hp : 3 ≤ p)
    (he : (p-1)*p^b < 2*p^a) : b < a := by
  by_contra! h
  have cmp := Nat.pow_le_pow_right (show 0 < p by omega) h
  exact (not_le.mpr he) (Nat.mul_le_mul (by omega) cmp)

-- h1 and h2 are the two compression inequalities at r-1 and r+d-1.
theorem componentBound (a d r m l u : ℕ) (hr : 1 ≤ r)
    (hs : r+l ≤ a+1) (hu : 1 ≤ u)
    (hm : d*u ≤ m) (hl : l+d*(u-1) ≤ m)
    (h1 : r-1 + 2*m ≤ a) (h2 : d + 2*(a+1-r-l) ≤ a) :
    4*d*u ≤ a+d := by
  have hdu : d*(u-1) + d = d*u := by
    rw [← Nat.mul_succ, show (u-1).succ = u by omega]
  rw [mul_assoc]
  omega

theorem energyRatio (a u : ℕ) (d : ℕ) (hd : d = 1 ∨ d = 2)
    (h : 4*d*u ≤ a+d) :
    (d = 1 ∧ u ≤ (a+1)/4) ∨ (d = 2 ∧ u ≤ (a+2)/8) := by
  rcases hd with rfl | rfl <;> omega

theorem ternaryEdge (a r m l u : ℕ) (ha : a+2 = 8*u)
    (hr : 1 ≤ r) (hlow : 2 ≤ l)
    (hm : 2*u ≤ m) (hl : l+2*(u-1) ≤ m)
    (h1 : r-1 + 2*m ≤ a) (h2 : 2 + 2*(a+1-r-l) ≤ a) :
    m = 2*u ∧ l = 2 ∧ r+1 = 4*u ∧ a = 2*(a-r-1)+2 := by
  omega

def cyclicNine (v x : List ℤ) : List ℤ :=
  (List.range 9).map fun t =>
    ((List.range 9).map fun i => v[i]?.getD 0 * x[(t+9-i)%9]?.getD 0).sum

def energy (x : List ℤ) : ℤ := (x.map fun z => z*z).sum

set_option maxRecDepth 4096 in
theorem witnessNine :
    let v : List ℤ := [0,1,1,-1,-1,-1,-1,1,1]
    let x : List ℤ := [2,2,0,-1,-2,-2,-1,0,2]
    energy x = 22 ∧ energy (cyclicNine v x) = 486 := by
  decide +kernel

theorem ternaryGap (n q : ℤ) (hq : 0 < q) (hn : n = 9*q^2)
    (h : q^3 * 486 ≤ (2*n-1)*(q*22)) : False := by
  rw [hn] at h
  nlinarith [show 0 < q^3 by exact pow_pos hq _]

theorem order125 (x y t : ℤ) (hm : 5 ∣ t) (ht : 4 ∣ t)
    (he : x^2+y^2+t^2 = 249) : False := by
  have lo : -16 < t := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hi : t < 16 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have zero : t = 0 := by omega
  rw [zero] at he
  have mod9 : ∀ v : ℤ, v^2 % 9 = 0 ∨ v^2 % 9 = 1 ∨ v^2 % 9 = 4 ∨ v^2 % 9 = 7 := by
    intro v
    have hv : v^2 % 9 = (v%9)^2 % 9 := by rw [sq, sq, ← Int.mul_emod]
    rw [hv]
    have lower : 0 ≤ v%9 := by omega
    have upper : v%9 ≤ 8 := by omega
    interval_cases v%9 <;> decide
  have hx := mod9 x
  have hy := mod9 y
  norm_num at he
  omega

#print axioms centralConstraint
#print axioms centralStep
#print axioms treeDivisibility
#print axioms classEnergy
#print axioms strictExponent
#print axioms componentBound
#print axioms energyRatio
#print axioms ternaryEdge
#print axioms witnessNine
#print axioms ternaryGap
#print axioms order125
end ShellEnergy
