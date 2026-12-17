import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Semiprime

theorem adjacentCoprime (n : ℕ) : Nat.Coprime n (n + 1) := by
  rw [Nat.coprime_self_add_right]
  simp

theorem coprimeFourthFactors (a b c : ℕ)
    (hab : Nat.Coprime a b) (hprod : a * b = c ^ 4) :
    ∃ x, a = x ^ 4 := by
  refine exists_eq_pow_of_mul_eq_pow ?_ hprod
  rw [gcd_eq_nat_gcd, hab.gcd_eq_one]
  exact isUnit_one

theorem quarticAdjacentBranches (v h : ℕ)
    (heq : h * (h + 1) = 2 * v ^ 4) :
    (∃ a b, h = a ^ 4 ∧ h + 1 = 2 * b ^ 4) ∨
    (∃ a b, h = 2 * a ^ 4 ∧ h + 1 = b ^ 4) := by
  have hcop := adjacentCoprime h
  rcases (show 2 ∣ h ∨ 2 ∣ h + 1 by omega) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hct : Nat.Coprime t (h + 1) := by
      have hc : Nat.Coprime (2 * t) (h + 1) := by rwa [← ht]
      exact (Nat.coprime_mul_iff_left.mp hc).2
    have hmul : t * (h + 1) = v ^ 4 := by
      rw [ht] at heq ⊢
      linarith
    obtain ⟨a, ha⟩ := coprimeFourthFactors t (h + 1) v hct hmul
    obtain ⟨b, hb⟩ := coprimeFourthFactors (h + 1) t v hct.symm (by
      simpa [Nat.mul_comm] using hmul)
    exact Or.inr ⟨a, b, by rw [ht, ha], hb⟩
  · have hht : Nat.Coprime h t := by
      rw [ht] at hcop
      exact (Nat.coprime_mul_iff_right.mp hcop).2
    have hmul : h * t = v ^ 4 := by
      rw [ht] at heq
      linarith
    obtain ⟨a, ha⟩ := coprimeFourthFactors h t v hht hmul
    obtain ⟨b, hb⟩ := coprimeFourthFactors t h v hht.symm (by
      simpa [Nat.mul_comm] using hmul)
    exact Or.inl ⟨a, b, ha, by rw [ht, hb]⟩

theorem fourthModThree (x : ℕ) : x ^ 4 % 3 = 0 ∨ x ^ 4 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (show 0 < 3 by decide)
  interval_cases x % 3 <;> decide

theorem firstQuarticBranchForcesThree (r a b : ℕ)
    (hr : Nat.Prime r)
    (hrform : r = 2 * a ^ 4 + 1)
    (hnext : a ^ 4 + 1 = 2 * b ^ 4) :
    r = 3 := by
  have ha := fourthModThree a
  have hb := fourthModThree b
  have hdiv : 3 ∣ r := by omega
  exact ((Nat.dvd_prime_two_le hr (by decide : 2 ≤ 3)).mp hdiv).symm

theorem squareGap (b y : ℕ) (hb : 1 < b) (hs : b ^ 2 = y ^ 2 + 1) : False := by
  have hlt : y < b := (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp (by omega)
  have hy : y ≠ 0 := by
    intro h
    rw [h] at hs
    nlinarith
  have hpos := Nat.pos_of_ne_zero hy
  nlinarith [Nat.pow_le_pow_left (show y + 1 ≤ b by omega) 2]

theorem secondQuarticBranchImpossible (b a : ℕ)
    (hbgt : 1 < b)
    (hb : b ^ 4 = 2 * a ^ 4 + 1) :
    False := by
  have hbmod : b ^ 4 % 2 = 1 := by rw [hb]; omega
  have hbod : b % 2 = 1 := by
    have hrange : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hrange with h | h
    · rw [Nat.pow_mod, h] at hbmod
      norm_num at hbmod
    · exact h
  obtain ⟨k, hbk⟩ : ∃ k, b = 2 * k + 1 := by
    refine ⟨b / 2, ?_⟩
    omega
  -- With t even and b^2 = 2t+1, the two factors are 2t and t+1.
  let t := 2 * (k * (k + 1))
  have hbs : b ^ 2 = 2 * t + 1 := by rw [hbk]; unfold t; ring
  have hcop : Nat.Coprime (2 * t) (t + 1) := by
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, adjacentCoprime t⟩
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    unfold t
    omega
  have hprod : (2 * t) * (t + 1) = a ^ 4 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hbs] at hb
    linarith only [hb]
  obtain ⟨x, hx⟩ := coprimeFourthFactors (2 * t) (t + 1) a hcop hprod
  apply squareGap b (x ^ 2) hbgt
  rw [hbs, hx]
  ring

-- The larger number need not be assumed prime in this final arithmetic step.
theorem semiprimeEndpoint (r p u k : ℕ) (hr : Nat.Prime r) (hu : u = p - r)
    (he : r ^ 2 = 2 * u ^ 2 + 1) (hk : 2 * u = k ^ 2) :
    r = 3 ∧ p = 5 := by
  have hke : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by omega)
  obtain ⟨v, hv⟩ := hke
  rw [hv] at hk
  have huf : u = 2 * v ^ 2 := by linarith only [hk]
  have hro : r % 2 = 1 := by
    have hsq : r ^ 2 % 2 = 1 := by omega
    rw [Nat.pow_mod] at hsq
    rcases (show r % 2 = 0 ∨ r % 2 = 1 by omega) with h | h
    · rw [h] at hsq
      norm_num at hsq
    · exact h
  obtain ⟨h, rh⟩ : ∃ h, r = 2 * h + 1 := ⟨r / 2, by omega⟩
  have hadj : h * (h + 1) = 2 * v ^ 4 := by
    have he' := he
    rw [huf, rh] at he'
    linarith only [he']
  have hr3 : r = 3 := by
    rcases quarticAdjacentBranches v h hadj with ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
    · exact firstQuarticBranchForcesThree r a b hr (by omega) (by omega)
    · have htwo := hr.two_le
      have hbg : 1 < b := by
        apply (Nat.pow_lt_pow_iff_left (n := 4) (by decide)).mp
        rw [one_pow]
        omega
      exact (secondQuarticBranchImpossible b a hbg (by omega)).elim
  rw [hr3] at he
  have hu2 : u = 2 := by nlinarith
  exact ⟨hr3, by omega⟩

#print axioms adjacentCoprime
#print axioms coprimeFourthFactors
#print axioms quarticAdjacentBranches
#print axioms fourthModThree
#print axioms firstQuarticBranchForcesThree
#print axioms squareGap
#print axioms secondQuarticBranchImpossible
#print axioms semiprimeEndpoint
end Semiprime
