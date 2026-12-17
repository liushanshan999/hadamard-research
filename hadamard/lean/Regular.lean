import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Regular

variable {G : Type} [AddCommGroup G] [Fintype G]

def rot (t : G) : G ≃ G where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t

def flip (t : G) : G ≃ G where
  toFun x := t - x
  invFun x := t - x
  left_inv x := sub_sub_cancel t x
  right_inv x := sub_sub_cancel t x

def dot (u v : G → ℤ) := ∑ y, u y * v y
def corr (u v : G → ℤ) (d : G) := ∑ y, u y * v (y+d)
def plus (u : G → ℤ) (x y : G) := u (x+y)
def minus (u : G → ℤ) (x y : G) := u (-x-y)
def circ (u : G → ℤ) (x y : G) := u (y-x)

variable (a b c d : G → ℤ) (x z : G)

theorem nn : dot (minus a x) (minus b z) = corr a b (x-z) := by
  unfold dot minus corr
  rw [← (flip (-x)).sum_comp (fun y => a y * b (y+(x-z)))]
  simp only [flip, Equiv.coe_fn_mk]
  congr 1
  funext y
  rw [show -x-y+(x-z) = -z-y by abel]

theorem pp : dot (plus a x) (plus b z) = corr b a (x-z) := by
  unfold dot plus corr
  rw [← (rot z).sum_comp (fun y => b y * a (y+(x-z)))]
  simp only [rot, Equiv.coe_fn_mk]
  congr 1
  funext y
  rw [show y+z+(x-z) = x+y by abel, add_comm y z, mul_comm]

theorem cc : dot (circ a x) (circ a z) = corr a a (x-z) := by
  unfold dot circ corr
  rw [← (rot (-x)).sum_comp (fun y => a y * a (y+(x-z)))]
  simp only [rot, Equiv.coe_fn_mk]
  congr 1
  funext y
  rw [show y + -x+(x-z) = y-z by abel, ← sub_eq_add_neg]

theorem nc : dot (minus b x) (circ a z) = dot (circ a x) (minus b z) := by
  unfold dot circ minus
  rw [← (rot (x-z)).sum_comp (fun y => a (y-x) * b (-z-y))]
  simp only [rot, Equiv.coe_fn_mk]
  congr 1
  funext y
  rw [show y+(x-z)-x = y-z by abel, show -z-(y+(x-z)) = -x-y by abel, mul_comm]

theorem pc : dot (plus b x) (circ a z) = dot (circ a x) (plus b z) := by
  unfold dot circ plus
  rw [← (rot (x-z)).sum_comp (fun y => a (y-x) * b (z+y))]
  simp only [rot, Equiv.coe_fn_mk]
  congr 1
  funext y
  rw [show y+(x-z)-x = y-z by abel, show z+(y+(x-z)) = x+y by abel, mul_comm]

theorem np : dot (minus a x) (plus b z) = dot (minus b x) (plus a z) := by
  unfold dot minus plus
  rw [← (flip (-x-z)).sum_comp (fun y => b (-x-y) * a (z+y))]
  simp only [flip, Equiv.coe_fn_mk]
  congr 1
  funext y
  rw [show -x-(-x-z-y) = z+y by abel, show z+(-x-z-y) = -x-y by abel, mul_comm]

theorem pn : dot (plus a x) (minus b z) = dot (plus b x) (minus a z) := by
  have h (u v : G → ℤ) : dot u v = dot v u := by simp [dot, mul_comm]
  rw [h, np, h]

def tile (i j : Fin 4) (x : G) : G → ℤ :=
  ![![-circ a x, minus b x, minus c x, minus d x],
    ![minus b x, circ a x, -plus d x, plus c x],
    ![minus c x, plus d x, circ a x, -plus b x],
    ![minus d x, -plus c x, plus b x, circ a x]] i j

def array (r s : Fin 4 × G) := tile a b c d r.1 s.1 r.2 s.2

omit [AddCommGroup G] in
theorem negateLeft (u v : G → ℤ) : dot (-u) v = -dot u v := by
  simp [dot, Finset.sum_neg_distrib]

omit [AddCommGroup G] in
theorem negateRight (u v : G → ℤ) : dot u (-v) = -dot u v := by
  simp [dot, Finset.sum_neg_distrib]

set_option maxHeartbeats 1200000 in
theorem gram [DecidableEq G] (n : ℤ)
    (h : ∀ t, corr a a t + corr b b t + corr c c t + corr d d t =
      if t = 0 then n else 0) (r s : Fin 4 × G) :
    (∑ j, array a b c d r j * array a b c d s j) = if r = s then n else 0 := by
  obtain ⟨i,u⟩ := r
  obtain ⟨l,v⟩ := s
  rw [Fintype.sum_prod_type]
  change (∑ j, dot (tile a b c d i j u) (tile a b c d l j v)) = _
  have eq := h (u-v)
  simp only [sub_eq_zero] at eq
  fin_cases i <;> fin_cases l <;>
    simp [Fin.sum_univ_succ, tile, negateLeft, negateRight, nn, pp, cc, nc, pc, np, pn] <;>
    first | exact eq | (rw [← eq]; abel)

theorem plusSum (f : G → ℤ) (t : G) : ∑ y, f (t+y) = ∑ y, f y := by
  simpa [rot, add_comm] using (rot t).sum_comp f

theorem minusSum (f : G → ℤ) (t : G) : ∑ y, f (t-y) = ∑ y, f y :=
  (flip t).sum_comp f

theorem rightSum (f : G → ℤ) (t : G) : ∑ y, f (y-t) = ∑ y, f y := by
  simpa only [rot, Equiv.coe_fn_mk, sub_eq_add_neg] using (rot (-t)).sum_comp f

theorem reflectedSum (f : G → ℤ) (t : G) : ∑ y, f (-y-t) = ∑ y, f y := by
  simp_rw [show ∀ y : G, -y-t = -t-y from fun y => by abel]
  exact minusSum f (-t)

theorem rowSums (k : ℤ) (ha : ∑ i, a i = k) (hb : ∑ i, b i = k)
    (hc : ∑ i, c i = k) (hd : ∑ i, d i = k) (r : Fin 4 × G) :
    (∑ j, array a b c d r j) = 2*k := by
  obtain ⟨i,t⟩ := r
  rw [Fintype.sum_prod_type]
  fin_cases i <;> simp [array, tile, Fin.sum_univ_succ, circ, minus, plus, plusSum,
    minusSum, rightSum, Finset.sum_neg_distrib, ha, hb, hc, hd] <;> ring

theorem columnSums (k : ℤ) (ha : ∑ i, a i = k) (hb : ∑ i, b i = k)
    (hc : ∑ i, c i = k) (hd : ∑ i, d i = k) (s : Fin 4 × G) :
    (∑ j, array a b c d j s) = 2*k := by
  obtain ⟨i,t⟩ := s
  rw [Fintype.sum_prod_type]
  have right (f : G → ℤ) : ∑ y, f (y+t) = ∑ y, f y := (rot t).sum_comp f
  fin_cases i <;> simp [array, tile, Fin.sum_univ_succ, circ, minus, plus, right,
    minusSum, reflectedSum, Finset.sum_neg_distrib, ha, hb, hc, hd] <;> ring

omit [Fintype G] in
theorem signs (ha : ∀ i, a i ^ 2 = 1) (hb : ∀ i, b i ^ 2 = 1)
    (hc : ∀ i, c i ^ 2 = 1) (hd : ∀ i, d i ^ 2 = 1) (r s : Fin 4 × G) :
    array a b c d r s ^ 2 = 1 := by
  obtain ⟨i,u⟩ := r
  obtain ⟨j,v⟩ := s
  fin_cases i <;> fin_cases j <;> simp [array, tile, circ, minus, plus, ha, hb, hc, hd]

#print axioms nn
#print axioms pp
#print axioms cc
#print axioms nc
#print axioms pc
#print axioms np
#print axioms pn
#print axioms negateLeft
#print axioms negateRight
#print axioms gram
#print axioms plusSum
#print axioms minusSum
#print axioms rightSum
#print axioms reflectedSum
#print axioms rowSums
#print axioms columnSums
#print axioms signs
end Regular
