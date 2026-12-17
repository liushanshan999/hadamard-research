import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Lift

def act (v : Fin 4 → ℚ) : Fin 4 → ℚ := ![-v 1, v 0, v 3, -v 2]
def dot (v w : Fin 4 → ℚ) : ℚ := v 0*w 0+v 1*w 1+v 2*w 2+v 3*w 3
def project (v : Fin 4 → ℚ) : Fin 4 → ℚ := fun i => (v i-act v i)/2

theorem actSkew (v w : Fin 4 → ℚ) : dot (act v) w = -dot v (act w) := by
  simp [dot, act]
  ring

theorem actNorm (v : Fin 4 → ℚ) : dot (act v) (act v) = dot v v := by
  simp [dot, act]
  ring

theorem actSquare (v : Fin 4 → ℚ) : act (act v) = -v := by
  funext i
  fin_cases i <;> simp [act]

theorem projectionDot (v w : Fin 4 → ℚ) :
    dot (project v) (project w) = dot v w/2 := by
  simp [dot, project, act]
  ring

theorem mixedProjection (v w : Fin 4 → ℚ) :
    2*dot (project v) (project w)+dot (project v) (act (project w)) =
      (2*dot v w+dot v (act w))/2 := by
  have hp : act (project w) = project (act w) := by
    funext i
    fin_cases i <;> simp [project, act] <;> ring
  rw [hp, projectionDot, projectionDot]
  ring

theorem tiltedNorm (v : Fin 4 → ℚ) :
    dot (fun i => 2*v i+act v i) (fun i => 2*v i+act v i) = 5*dot v v := by
  simp [dot, act]
  ring

#print axioms actSkew
#print axioms actNorm
#print axioms actSquare
#print axioms projectionDot
#print axioms mixedProjection
#print axioms tiltedNorm
end Lift
