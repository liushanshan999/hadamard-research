import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace LongChains

theorem centralRun (p t : ℝ) (s : ℕ → ℝ) (L : ℕ)
    (step : ∀ j < L, s (j+1) = p*s j - (p-1)*t) :
    s L = t + p^L*(s 0 - t) := by
  induction L with
  | zero => ring
  | succ L ih =>
    have h := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
    rw [step L (Nat.lt_succ_self L), h, pow_succ]
    ring

-- x is the amplification p^L of a nonempty run with unchanged labels.
theorem nonreturn (x q t s : ℝ) (hx : 1 < x) (hq : 1 < q) (hne : x ≠ q)
    (ht : t ≠ 0) (start : s = 0 ∨ s = -(q-1)*t) :
    t + x*(s-t) ≠ 0 ∧ t + x*(s-t) ≠ -(q-1)*t := by
  have h1 := mul_ne_zero (show 1-x ≠ 0 by linarith) ht
  have h2 := mul_ne_zero (sub_ne_zero.mpr hne) ht
  have h3 := mul_ne_zero (show 1-q*x ≠ 0 by nlinarith) ht
  have h4 := mul_ne_zero (show q ≠ 0 by linarith) h1
  rcases start with rfl | rfl
  · exact ⟨fun h => h1 (by linarith), fun h => h2 (by linarith)⟩
  · exact ⟨fun h => h3 (by linarith), fun h => h4 (by linarith)⟩

-- In the basis A,B,C the three possible planes through D have two equal coordinates.
theorem noOrdinaryExit (s h b z : ℝ) (hs : s ≠ 0) (hb : s ≠ -b)
    (hz : h = 0 → z ≠ 0) :
    ¬ ((h = 0 ∧ -h = z) ∨ (s = 0 ∧ b = z) ∨ (s = h ∧ b = -h)) := by
  rintro (⟨ha, ha'⟩ | ⟨ha, _⟩ | ⟨ha, ha'⟩)
  · exact hz ha (by linarith)
  · exact hs ha
  · exact hb (by linarith)

-- m = p^(a-2); the two strict bounds would require (p-1)^2 < 4.
theorem noEarlyV (p q m : ℤ) (hp : 3 ≤ p) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (lo : (p-1)*m < 2*q) (hi : (p-1)*q < 2*m) : False := by
  linarith [mul_le_mul_of_nonneg_right (show 2 ≤ p-1 by omega) hm,
    mul_le_mul_of_nonneg_right (show 2 ≤ p-1 by omega) hq]

theorem qCompression (p q m : ℤ) (hm : 3 ≤ m) (hq : 3 ≤ q) :
    2*m*p^2*q ≤ (p*m)^2*(q-1) := by
  have h : 2*q ≤ m*(q-1) := by nlinarith
  have h' := mul_le_mul_of_nonneg_left h
    (mul_nonneg (show 0 ≤ m by omega) (sq_nonneg p))
  linarith

-- A mixed component at each of k distinct layers costs at least 2(k-1) powers.
theorem mixedBudget (p q k a : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hk : 1 ≤ k)
    (he : (p-1)*(q-1)*p^(2*(k-1)) < 2*p^a*q) : k ≤ a/2+1 := by
  by_contra! h
  have e : a+1 ≤ 2*(k-1) := by omega
  have hc : 2*q ≤ (p-1)*(q-1)*p := by
    have lower := Nat.mul_le_mul (Nat.mul_le_mul_right (q-1) (show 2 ≤ p-1 by omega)) hp
    omega
  have hpw := Nat.pow_le_pow_right (show 0 < p by omega) e
  have h1 := Nat.mul_le_mul_right (p^a) hc
  have h2 := Nat.mul_le_mul_left ((p-1)*(q-1)) hpw
  rw [pow_succ] at h2
  exact (not_le.mpr he) (by
    calc
      2*p^a*q = 2*q*p^a := by ring
      _ ≤ (p-1)*(q-1)*p*p^a := h1
      _ = (p-1)*(q-1)*(p^a*p) := by ring
      _ ≤ _ := h2)

theorem pairedBudget (p q a u v : ℕ) (hp : 3 ≤ p) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (lo : p^(2*(u-1)) < p^a*q) (hi : q*p^(2*(v-1)) < p^a) :
    u+v ≤ a+1 := by
  have he := Nat.mul_lt_mul_of_lt_of_le lo
    (le_refl (p^(2*(v-1)))) (pow_pos (show 0 < p by omega) _)
  have hlt : p^(2*(u-1)+2*(v-1)) < p^(a+a) := by
    rw [pow_add, pow_add]
    refine lt_trans he ?_
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hi (pow_pos (by omega) _)
  by_contra! h
  exact (not_le.mpr hlt) (Nat.pow_le_pow_right (by omega) (by omega))

theorem threeQuarters (a k v u : ℕ) (hk : k ≤ a/2+1)
    (hsum : k+v = u) (h : u+v ≤ a+1) : u ≤ (3*a+4)/4 := by
  omega

-- On the first W shell the two projected sums coincide. Count only later W
-- layers of its own colour as exceptions, not every later use of that colour.
theorem firstW (a d r k v u e : ℕ)
    (hc : u = k+v) (he : a+k ≤ e+d+1+r)
    (hv : e+v ≤ a) : u ≤ d+r+1 := by
  omega

-- No integer in the given residue class lies strictly between m-2P and m.
theorem residueLine (P m z : ℤ) (hp : 0 < P) (hz : 2*P ∣ z-m) :
    2*(m-P)*z + m*(2*P-m) ≤ z^2 := by
  obtain ⟨k, hk⟩ := hz
  have h : 0 ≤ (z-m)*(z-m+2*P) := by
    rcases le_or_gt 0 k with h | h
    · have hl : 0 ≤ z-m := by rw [hk]; exact mul_nonneg (by omega) h
      exact mul_nonneg hl (by omega)
    · have hl := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
        (show 0 ≤ 2*P by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  linarith

theorem jointEnergy (P m : ℤ) (l : Finset ℕ) (z : ℕ → ℤ)
    (hm : 1 ≤ m) (hp : m ≤ P) (hq : P ≤ (l.card : ℤ))
    (hz : ∀ i ∈ l, 2*P ∣ z i-m) :
    (l.card : ℤ)*P ≤ (∑ i ∈ l, (z i)^2) + (∑ i ∈ l, z i)^2 := by
  have h := Finset.sum_le_sum (s := l)
    (fun i hi => residueLine P m (z i) (by omega) (hz i hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have ht : 2*P-1 ≤ m*(2*P-m) := by
    nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 2*P-m-1 by omega)]
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ (l.card : ℤ) by omega)
  have hv : (P-m)^2 ≤ (l.card : ℤ)*(P-1) := by
    nlinarith [mul_le_mul (show P-m ≤ (l.card : ℤ) by omega)
      (show P-m ≤ P-1 by omega) (show 0 ≤ P-m by omega) (show 0 ≤ (l.card : ℤ) by omega)]
  linarith [sq_nonneg ((∑ i ∈ l, z i) + (m-P))]

theorem enoughColumns (a u r t : ℕ) (hu : 2*a+5 ≤ 3*u)
    (hr : r ≤ a/2+1) (ht : 2*u ≤ r+t+a/2+1) (hrt : t < r) :
    a+(r-t) ≤ 2*(u-1) := by
  omega

theorem twoThirds (a u d r t : ℕ)
    (hd : d+u ≤ a) (he : u ≤ d+r+1) (hr : r ≤ a/2+1)
    (ht : 2*u ≤ r+t+a/2+1)
    (hc : 0 < d → d+r+min r t ≤ a+1) : u ≤ (2*a+4)/3 := by
  by_cases h : d = 0
  · omega
  · have := hc (by omega)
    omega

theorem firstShellBudget (a u d r : ℕ) (ha : 3 ≤ a) (hu : 2*a+2 ≤ 3*u)
    (he : u ≤ d+r+1) (hr : 2*r ≤ a) :
    a/2+1 < u ∧ a+1 ≤ 2*(u-1) ∧ 0 < d := by
  omega

theorem tightCase (a u d r : ℕ) (hu : 2*a+2 ≤ 3*u)
    (hd : d+u ≤ a) (he : u ≤ d+r+1) (hc : d+2*r ≤ a) :
    a = 3*d+2 ∧ u = 2*d+2 ∧ r = d+1 ∧ d+u = a := by
  omega

theorem oppositeCase (a u d r t : ℕ) (hu : 2*a+2 ≤ 3*u)
    (he : u ≤ d+r+1) (hr : 2*r ≤ a) (ht : 2*u ≤ r+t+a/2) (hrt : t < r) :
    2 ≤ d ∧ a+(r-t)+2 ≤ 2*(u-1) ∧ a+1 ≤ d+r+t := by
  omega

-- There is one common residue in each class, up to an overall sign.
theorem strongJointEnergy (P m : ℤ) (l : Finset ℕ) (z : ℕ → ℤ)
    (hm : 1 ≤ m) (hp : m ≤ P) (hp' : 3 ≤ P) (hq : 9*P ≤ (l.card : ℤ))
    (hz : ∀ i ∈ l, 2*P ∣ z i-m) :
    3*(l.card : ℤ)*P < 2*((∑ i ∈ l, (z i)^2) + (∑ i ∈ l, z i)^2) := by
  have h := Finset.sum_le_sum (s := l)
    (fun i hi => residueLine P m (z i) (by omega) (hz i hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have ht : 2*P-1 ≤ m*(2*P-m) := by
    nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 2*P-m-1 by omega)]
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ (l.card : ℤ) by omega)
  have hv : 2*(P-m)^2 < (l.card : ℤ)*(P-2) := by
    have h1 := mul_le_mul_of_nonneg_right hq (show 0 ≤ P-2 by omega)
    have h2 := mul_self_le_mul_self (show 0 ≤ P-m by omega) (show P-m ≤ P by omega)
    nlinarith [mul_nonneg (show 0 ≤ P-3 by omega) (show 0 ≤ P by omega)]
  linarith [sq_nonneg ((∑ i ∈ l, z i) + (m-P))]

theorem combinedContradiction (p q D R A E : ℤ) (hp : 3 ≤ p) (hq : 0 < q)
    (hd : 9 ≤ D) (hr : 0 ≤ R) (hexp : p*A ≤ D*R) (ha : 0 ≤ A)
    (lo : 3*(D-1)*q*R < 2*E) (hi : E < 4*A*q) : False := by
  have h1 : 8*A ≤ 3*(D-1)*R := by
    nlinarith [mul_le_mul_of_nonneg_right hp ha, mul_le_mul_of_nonneg_right hd hr]
  linarith [mul_le_mul_of_nonneg_right h1 hq.le]

#print axioms centralRun
#print axioms nonreturn
#print axioms noOrdinaryExit
#print axioms noEarlyV
#print axioms qCompression
#print axioms mixedBudget
#print axioms pairedBudget
#print axioms threeQuarters
#print axioms firstW
#print axioms residueLine
#print axioms jointEnergy
#print axioms enoughColumns
#print axioms twoThirds
#print axioms firstShellBudget
#print axioms tightCase
#print axioms oppositeCase
#print axioms strongJointEnergy
#print axioms combinedContradiction
end LongChains
