import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix
namespace Period

theorem fixedTable (a b c d : ℤ) (h0 : a+2*b+2*c-d=0)
    (h1 : 4*b+c-d=0) (h2 : a+4*b-c=0) :
    b = -a ∧ c = -3*a ∧ d = -7*a ∧ 2*(a^2+b^2+c^2)+d^2=71*a^2 := by
  have hb : b = -a := by linarith
  have hc : c = -3*a := by linarith
  have hd : d = -7*a := by linarith
  exact ⟨hb,hc,hd,by rw [hb,hc,hd]; ring⟩

-- Successive commutators with the signed shift minus its inverse.
-- d is displacement, n is the order of differentiation.
theorem propagate (v : ℕ → ℕ → ℤ → ℚ)
    (hz : ∀ n i, v (n+1) 0 i = 0)
    (hs : ∀ n i, v (n+1) 0 i = 2*(v n 1 i - v n 1 (i-1)))
    (hr : ∀ n d i, v (n+1) (d+1) i =
      v n d (i+1) - v n d i + v n (d+2) i - v n (d+2) (i-1))
    (hav : ∀ n d, (∀ i, v (n+1) d i = v (n+1) d (i-1)) →
      ∀ i, v (n+1) d i = 0) :
    ∀ d n i, v (n+1) d i = 0 := by
  suffices ∀ d, (∀ n i, v (n+1) d i = 0) ∧ (∀ n i, v (n+1) (d+1) i = 0) from
    fun d => (this d).1
  intro d
  induction d with
  | zero =>
    refine ⟨hz,fun n => hav n 1 (fun i => ?_)⟩
    linarith only [hz (n+1) i, hs (n+1) i]
  | succ d ih =>
    refine ⟨ih.2,fun n => hav n (d+2) (fun i => ?_)⟩
    linarith only [hr (n+1) d i, ih.2 (n+1) i, ih.1 n (i+1), ih.1 n i]

theorem induced {I : Type} [Fintype I]
    (J : Matrix I I ℚ) (U : Matrix I (Fin 4) ℚ) (L : Matrix (Fin 4) I ℚ)
    (S : Matrix (Fin 4) (Fin 4) ℚ) (hl : L*U = 1) (hj : Jᵀ = -J)
    (hu : J*U = U*S) (hc : J*(U*Uᵀ) = U*Uᵀ*J) : Sᵀ = -S := by
  have ht : Sᵀ * Uᵀ = -(Uᵀ * J) := by
    rw [← transpose_mul, ← hu, transpose_mul, hj, Matrix.mul_neg]
  have hv : U*S*Uᵀ = -(U*Sᵀ*Uᵀ) := by
    rw [← hu, Matrix.mul_assoc, hc, Matrix.mul_assoc U Sᵀ, ht, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
  have h := congrArg (fun M => L*M*Lᵀ) hv
  have hr : Uᵀ*Lᵀ = 1 := by rw [← transpose_mul, hl, transpose_one]
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hl, Matrix.one_mul] at h
  rw [Matrix.mul_assoc, hr, Matrix.mul_one, Matrix.mul_assoc, hr, Matrix.mul_one] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

theorem nonsquare : ¬ IsSquare (2 : ℚ) := by
  exact Rat.isSquare_natCast_iff.not.mpr Nat.prime_two.not_isSquare

def minor3 (a b c d e f g h i : ℚ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

set_option maxHeartbeats 800000 in
theorem skewDet (a b c d e f : ℚ) :
    (!![0,a,b,c; -a,0,d,e; -b,-d,0,f; -c,-e,-f,0] : Matrix (Fin 4) (Fin 4) ℚ).det =
      (a*f-b*e+c*d)^2 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three, submatrix_apply, Finset.univ_eq_empty,
    Finset.sum_empty]
  change (-1:ℚ)^0 * 0 * minor3 0 d e (-d) 0 f (-e) (-f) 0 +
    ((-1)^1 * a * minor3 (-a) d e (-b) 0 f (-c) (-f) 0 +
    ((-1)^2 * b * minor3 (-a) 0 e (-b) (-d) f (-c) (-e) 0 +
    ((-1)^3 * c * minor3 (-a) 0 d (-b) (-d) 0 (-c) (-e) (-f) + 0))) = _
  unfold minor3
  ring

theorem skewNotTwo (a b c d e f : ℚ) :
    (!![0,a,b,c; -a,0,d,e; -b,-d,0,f; -c,-e,-f,0] : Matrix (Fin 4) (Fin 4) ℚ).det ≠ 2 := by
  rw [skewDet, sq]
  exact fun h => nonsquare ⟨_, h.symm⟩

theorem normAnisotropic (x y : ℚ) (h : x^2 - 2*y^2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y=0
  · rw [hy] at h
    exact ⟨by nlinarith,hy⟩
  exfalso
  apply nonsquare
  refine ⟨x/y,?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
  linarith

def quad (a b c d : ℤ) := a^2-c^2+2*a*c+2*b*d
def polar (a b c d A B C D : ℤ) := (a+c)*(A+C)-2*c*C+b*D+B*d

theorem polarIdentity (a b c d A B C D : ℤ) :
    quad (B*a-b*A) 0 (B*c-b*C) 0 =
      B^2*quad a b c d+b^2*quad A B C D-2*b*B*polar a b c d A B C D := by
  unfold quad polar
  ring

theorem lineFree (a b c d A B C D : ℤ) (hb : b ≠ 0) (hB : B ≠ 0)
    (h1 : quad a b c d = 0) (h2 : quad A B C D = 0)
    (hp : polar a b c d A B C D = 0) :
    B*a=b*A ∧ B*c=b*C ∧ B*d=b*D := by
  have h := polarIdentity a b c d A B C D
  rw [h1,h2,hp] at h
  unfold quad at h
  have hn : ((B*a-b*A)+(B*c-b*C))^2-2*(B*c-b*C)^2 = 0 := by linarith
  have hq : (((B*a-b*A)+(B*c-b*C) : ℤ) : ℚ)^2-2*((B*c-b*C : ℤ) : ℚ)^2 = 0 := by
    exact_mod_cast hn
  obtain ⟨hu,hv⟩ := normAnisotropic _ _ hq
  have hc : B*c-b*C=0 := by exact_mod_cast hv
  have ha : (B*a-b*A)+(B*c-b*C)=0 := by exact_mod_cast hu
  have hx : B*a=b*A := by linarith
  have hy : B*c=b*C := by linarith
  refine ⟨hx,hy,?_⟩
  have h3 : 2*b*B*(B*d-b*D) = 0 := by
    have k : (B*a)^2-(B*c)^2+2*(B*a)*(B*c) = (b*A)^2-(b*C)^2+2*(b*A)*(b*C) := by
      rw [hx,hy]
    unfold quad at h1 h2
    linarith only [k, congrArg (fun z => B^2*z) h1, congrArg (fun z => b^2*z) h2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide) hb) hB))

#print axioms fixedTable
#print axioms propagate
#print axioms induced
#print axioms nonsquare
#print axioms skewDet
#print axioms skewNotTwo
#print axioms normAnisotropic
#print axioms polarIdentity
#print axioms lineFree
end Period
