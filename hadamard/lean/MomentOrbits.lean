import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace MomentOrbits

theorem rationalGap (k : ℤ) (hk : 10 ≤ k) :
    (k + 3)^2 < k^2 + 9*k - 1 := by
  linarith

def weight : ℕ → ℕ
  | 0 => 1
  | i+1 => weight i * (i+1)^(i+1) * (i+4)^(i+4)

set_option exponentiation.threshold 1200 in
theorem smallOrbitGap (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 9) :
    3^(k*(k+3)) * weight k ^ 10 < (k+3)^(10*k*(k+3)) := by
  interval_cases k <;> decide

#print axioms rationalGap
#print axioms smallOrbitGap

end MomentOrbits
