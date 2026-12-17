import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace QuarterTable

-- Input is the spectrum of the two-layer core, divided by four.
def phi (v0 v1 v2 v3 u0 u1 u2 u3 : ℤ) :=
  v0-v1+v2-v3+u0-u1-u2+u3+4*(v2-v1)

theorem noWhole (K p a : ℤ) (hk : 0 < K) (hp : ¬2 ∣ p)
    (he : phi (4*(1+(K-1)*p)) 0 (p-1) (p-1) 0 0 0 0 + 8*K*a = 0) :
    False := by
  unfold phi at he
  have h : 4*K*(p+2*a) = 0 := by linarith
  have hx := (mul_eq_zero.mp h).resolve_left (by omega)
  omega

theorem noHalves (K p a : ℤ) (hk : 0 < K) (hp : ¬2 ∣ p)
    (he : phi (4*(1+(K-1)*p)) (4*K*p) (p-1) (p-1) 0 0 0 0 + 32*K*a = 0) :
    False := by
  unfold phi at he
  have h : 16*K*(2*a-p) = 0 := by linarith
  have hx := (mul_eq_zero.mp h).resolve_left (by omega)
  omega

theorem liftedDifferences (K p D A B : ℤ)
    (hp : p = 1+K+32*K*D) (ha : 32*A = 6*K+32*(6*K-4)*D)
    (hb : 32*B = K+32*(K+1)*D) :
    4*(1+(K-1)*p)+2*K*p-2*K = 32*K*A ∧
    p-1+K*p-2*K = 32*K*B ∧
    p^2-1-2*K = 32*K*(B+p*D) ∧
    4*(1+(K-1)*p)+2*K*p-4 = (6*K-4)*p := by
  subst p
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [congrArg (fun t => K*t) ha]
  · linarith only [congrArg (fun t => K*t) hb]
  · linarith only [congrArg (fun t => K*t) hb]
  · ring

theorem integralNumerator (K p D z A B x : ℤ)
    (hK : 32 ∣ K) (hd : 2 ∣ D) (hz : ¬ 2 ∣ z)
    (ha : 32*A = 6*K+32*(6*K-4)*D) (hb : 32*B = K+32*(K+1)*D) :
    4 ∣ 4*x+A-2*B+2*(p+1)*(z+1) := by
  obtain ⟨k,rfl⟩ := hK
  obtain ⟨d,rfl⟩ := hd
  have ht : 2 ∣ z+1 := by omega
  obtain ⟨r,hr⟩ := ht
  rw [hr]
  refine ⟨x+k+64*k*d-3*d+(p+1)*r, ?_⟩
  linarith only [ha,hb]

theorem positiveColumns (p D z A B x Y : ℤ)
    (hp : 0 < p) (hd : 0 ≤ D) (hz : 3 ≤ z)
    (ha : 0 ≤ A ∧ A ≤ p) (hb : 0 ≤ B)
    (hx : x = D+p*z) (hy : 4*Y = 4*x+A-2*B+2*(p+1)*(z+1))
    (hB : B ≤ p) :
    0 ≤ Y+B-A-p*(z+1) ∧ 0 ≤ Y+B-p*(z+1) ∧ 0 ≤ Y := by
  have ht := mul_le_mul_of_nonneg_left hz hp.le
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem margins (p z A B x Y : ℤ)
    (hy : 4*Y = 4*x+A-2*B+2*(p+1)*(z+1)) :
    2*(x+z+1)+2*x = (Y+B-A-p*(z+1)) + (Y+B-p*(z+1)) + 2*Y := by
  linarith

theorem allDirections (K p D z A B x Y M m : ℤ)
    (hx : x = D+p*z) (hm : M = B+p*x+Y) :
    let F := 32*K
    let u := x+z+1
    let y0 := Y+B-A-p*(z+1)
    let y1 := Y+B-p*(z+1)
    let goal := m+F*M
    m+F*A+F*(p*u+y0) = goal ∧
    m+F*(p*u+y1) = goal ∧
    m+F*B+F*(p*x+Y) = goal ∧
    m+F*(B+p*D)+F*(Y+p^2*z) = goal ∧
    m+F*A-(6*K-4)*p+F*y0 = goal-p*(F*u+6*K-4) ∧
    m+F*y1 = goal-p*(F*u) := by
  subst M
  subst x
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem widths (K x z : ℤ) (hk : 1 ≤ K) :
    let u := x+z+1
    let h := 2*K+8*K*(2*u+2*x+2*z)
    let s := 32*K*u
    s-h = 14*K ∧ s+6*K-4-h = 20*K-4 ∧ h ≤ s ∧ h ≤ s+6*K-4 := by
  dsimp
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> linarith

theorem size (K p D z A B x Y M : ℤ)
    (hp : p = 1+K+32*K*D) (ha : 32*A = 6*K+32*(6*K-4)*D)
    (hb : 32*B = K+32*(K+1)*D) (hx : x = D+p*z)
    (hy : 4*Y = 4*x+A-2*B+2*(p+1)*(z+1)) (hm : M = B+p*x+Y) :
    let u := x+z+1
    let h := 2*K+8*K*(2*u+2*x+2*z)
    4*p*h+2*(32*K*u)+6*K-4 = 14*K-4+128*K*M := by
  dsimp
  subst M
  subst x
  subst p
  linarith only [congrArg (fun t => K*t) ha, congrArg (fun t => K*t) hb,
    congrArg (fun t => K*t) hy]

#print axioms noWhole
#print axioms noHalves
#print axioms liftedDifferences
#print axioms integralNumerator
#print axioms positiveColumns
#print axioms margins
#print axioms allDirections
#print axioms widths
#print axioms size
end QuarterTable
