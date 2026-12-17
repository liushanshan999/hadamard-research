import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace LargeFactor

-- Equality of squares gives two branches in an integral domain.  A nonzero
-- residue with odd characteristic selects the branch compatible with that
-- residue.
theorem sameRootFromResidue
    {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    (φ : R →+* S) (x y : R)
    (hsq : x^2 = y^2) (hres : φ x = φ y)
    (hnonzero : φ x ≠ 0)
    (htwo : ∀ t : S, t+t = 0 → t = 0) :
    x = y := by
  have hfactor : (x-y)*(x+y) = 0 := by
    calc
      (x-y)*(x+y) = x^2-y^2 := by ring
      _ = 0 := by rw [hsq, sub_self]
  rcases mul_eq_zero.mp hfactor with hplus | hminus
  · exact sub_eq_zero.mp hplus
  · have hmap := congrArg φ hminus
    simp only [map_add, map_zero] at hmap
    rw [← hres] at hmap
    have hmul : (2 : S) * φ x = 0 := by
      calc
        (2 : S) * φ x = φ x + φ x := by ring
        _ = 0 := hmap
    have hdouble : φ x + φ x = 0 := by simpa only [two_mul] using hmul
    exact False.elim (hnonzero (htwo (φ x) hdouble))

-- A difference of two signs is 0 or has absolute value 2.  If an odd
-- multiplier makes that difference divisible by 4, the signs must agree.
theorem oddMultipleFourForcesEqual (m a b : ℤ)
    (hm : m % 2 = 1)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hd : 4 ∣ m * (a-b)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · rcases hd with ⟨k, hk⟩
    omega
  · rcases hd with ⟨k, hk⟩
    omega
  · rfl

theorem oddMultipleFourForcesEqualOn
    {I : Type} (m : ℤ) (a b : I → ℤ)
    (hm : m % 2 = 1)
    (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hd : ∀ i, 4 ∣ m * (a i-b i)) :
    ∀ i, a i = b i := by
  intro i
  exact oddMultipleFourForcesEqual m (a i) (b i) hm (ha i) (hb i) (hd i)

-- The exact center-slice energy threshold is already impossible from p>2m:
-- 2mp-1 is strictly larger than m^2+(m-1)^2.
theorem centerEnergyContradiction (m p q : ℤ)
    (hm : 1 ≤ m) (hp : 2*m < p)
    (hq : q = 2*m*p-1)
    (henergy : q ≤ m^2+(m-1)^2) : False := by
  have hmpos : 0 < m := by omega
  have hgap : 0 < p-2*m := by omega
  have hmul := mul_pos hmpos hgap
  rw [mul_sub] at hmul
  have hqLower : 4*m^2-1 < q := by rw [hq]; nlinarith
  nlinarith

-- A vanishing integer residue is divisibility by the modulus.
theorem zmodZeroGivesDvd (p : ℕ) (a : ℤ) (h : (a : ZMod p) = 0) :
    (p : ℤ) ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h

-- A multiple of a positive modulus strictly between its negatives is zero.
theorem smallMultipleIsZero (p a : ℤ)
    (hp : 0 < p) (hlo : -p < a) (hhi : a < p) (hd : p ∣ a) : a = 0 := by
  obtain ⟨k, rfl⟩ := hd
  have hklo : -1 ≤ k := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hp.le]
  have hkhi : k ≤ 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hp.le]
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with h | h | h
  · subst k
    simp
    omega
  · simp [h]
  · subst k
    simp
    omega

#print axioms sameRootFromResidue
#print axioms oddMultipleFourForcesEqual
#print axioms oddMultipleFourForcesEqualOn
#print axioms centerEnergyContradiction
#print axioms zmodZeroGivesDvd
#print axioms smallMultipleIsZero
end LargeFactor
