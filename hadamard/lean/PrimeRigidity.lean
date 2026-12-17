import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace PrimeRigidity

-- A root modulo a local quotient is determined by its sign in the residue field.
theorem localRoot {R : Type} [CommRing R] (x t : R)
    (hs : x^2 = t^2) (hu : IsUnit (x+t)) : x = t := by
  apply sub_eq_zero.mp
  exact hu.mul_right_cancel (by rw [zero_mul, mul_comm, ← sq_sub_sq, hs, sub_self])

-- In the integral power basis, a small difference divisible by P^2 vanishes.
theorem smallDifference (P d : ℤ) (hp : 3 ≤ P)
    (lo : -2*P ≤ d) (hi : d ≤ 2*P) (hd : P^2 ∣ d) : d = 0 := by
  obtain ⟨k, rfl⟩ := hd
  have h : 2*P < P^2 := by nlinarith
  have hp2 := sq_nonneg P
  rcases lt_trichotomy k 0 with hneg | hz | hpos
  · nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp2]
  · rw [hz, mul_zero]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hp2]

theorem squareGap (P u : ℤ) (hp : 3 ≤ P) (h : u^2 + 1 = P^2) : False := by
  by_cases hi : P ≤ u
  · nlinarith
  by_cases lo : u ≤ -P
  · nlinarith
  nlinarith [mul_nonneg (show 0 ≤ P-1-u by omega) (show 0 ≤ P-1+u by omega)]

theorem evenObstruction (P u : ℤ) (hp : 3 ≤ P) (ho : P % 2 = 1)
    (he : u % 2 = 0) (lo : -2*P ≤ u) (hi : u ≤ 2*P)
    (hd : P^2 ∣ u^2+1) : False := by
  obtain ⟨k, hk⟩ := hd
  have hp2 : 1 < P^2 := by nlinarith
  have pos : 0 < k := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg P) hn]
  have cap : k ≤ 4 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left (show 5 ≤ k by omega) (sq_nonneg P),
      mul_nonneg (show 0 ≤ 2*P-u by omega) (show 0 ≤ 2*P+u by omega)]
  have hm : k % 4 = 1 := by
    have hh : k = 1 + 4*((u/2)^2 - ((P/2)^2 + P/2)*k) := by
      have e : u = 2*(u/2) := by omega
      have o : P = 2*(P/2)+1 := by omega
      rw [e, o] at hk
      linarith
    omega
  rw [show k = 1 by omega, mul_one] at hk
  exact squareGap P u hp hk

-- For powers of the same odd prime, either P^2 divides n or P^2 >= 3n.
theorem descent (n P u N : ℤ) (hn : 0 < n) (hp : 3 ≤ P)
    (ho : P % 2 = 1) (he : u % 2 = 0) (lo : -2*P ≤ u) (hi : u ≤ 2*P)
    (powers : P^2 ∣ n ∨ 3*n ≤ P^2) (hN : 0 < N)
    (eq : u^2 + P^2*N = 2*n-1) : False := by
  rcases powers with ⟨m, hm⟩ | hbig
  · apply evenObstruction P u hp ho he lo hi
    refine ⟨2*m-N, ?_⟩
    rw [hm] at eq
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ N by omega) (sq_nonneg P)]

-- Newton iteration for an inverse square root, written without division.
theorem inverseStep {R : Type} [CommRing R] (w u v : R)
    (hv : 2*v = u*(3-w*u^2)) :
    4*(1-w*v^2) = (1-w*u^2)^2 * (4-w*u^2) := by
  rw [show 4*(1-w*v^2) = 4-w*(2*v)^2 by ring, hv]
  ring

#print axioms localRoot
#print axioms smallDifference
#print axioms squareGap
#print axioms evenObstruction
#print axioms descent
#print axioms inverseStep
end PrimeRigidity
