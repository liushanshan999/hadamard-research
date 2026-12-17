import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Fiber13

variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Sites (G : Type) := Fin 4 × G

def shift (t : G) : Sites G ≃ Sites G where
  toFun x := (x.1, x.2+t)
  invFun x := (x.1, x.2-t)
  left_inv x := by simp
  right_inv x := by simp

def reverseAt (t : G) : Sites G ≃ Sites G where
  toFun x := (x.1, -(x.2+t))
  invFun x := (x.1, -(x.2+t))
  left_inv x := by simp [add_assoc]
  right_inv x := by simp [add_assoc]

def dot (f g : Sites G → ℤ) (t : G) := ∑ x, f x * g (shift t x)
def compress (e b : Sites G → ℤ) (x : Sites G) := e x + 12*b x

variable (e b : Sites G → ℤ)

theorem symmetricCross (he : ∀ i j, e (i,-j) = e (i,j))
    (hb : ∀ i j, b (i,-j) = b (i,j)) (t : G) : dot b e t = dot e b t := by
  unfold dot
  rw [← (reverseAt t).sum_comp (fun x => b x * e (shift t x))]
  apply Finset.sum_congr rfl
  intro x _
  change b (x.1,-(x.2+t)) * e (x.1,-(x.2+t)+t) = e x * b (x.1,x.2+t)
  rw [hb, show -(x.2+t)+t = -x.2 by simp [add_assoc], he, mul_comm]

theorem crossParity (he : ∀ x, e x = -1 ∨ e x = 1) (t : G) :
    2 ∣ dot e b t - ∑ x, b x := by
  unfold dot
  rw [← (shift t).sum_comp b, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro x _
  rcases he x with h|h <;> rw [h] <;> omega

theorem mod48 (he : ∀ x, e x = -1 ∨ e x = 1)
    (er : ∀ i j, e (i,-j) = e (i,j)) (br : ∀ i j, b (i,-j) = b (i,j))
    (hz : 48 ∣ dot (compress e b) (compress e b) 0 - dot e e 0) (t : G) :
    48 ∣ dot (compress e b) (compress e b) t - dot e e t := by
  have expand (u : G) : dot (compress e b) (compress e b) u - dot e e u =
      24*dot e b u + 144*dot b b u := by
    rw [show (24:ℤ)*dot e b u = 12*dot e b u + 12*dot b e u by
      rw [symmetricCross e b er br]; ring]
    unfold dot compress
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [expand] at hz ⊢
  have := crossParity e b he 0
  have := crossParity e b he t
  omega

theorem fixedBudget (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 24*121 + 240 + 48*a + 120*b + 168*c = 3192) :
    a = 1 ∧ b = 0 ∧ c = 0 := by omega

theorem energyGap (u : Fin 24 → ℤ) (hu : ∀ i, -12 ≤ u i ∧ u i ≤ 12)
    (he : ∀ i, 2 ∣ u i) : (∑ i, u i ^ 2) ≠ 3452 := by
  intro hsum
  have total : (∑ i, (144 - u i ^ 2)) = 4 := by
    rw [Finset.sum_sub_distrib, hsum]
    norm_num
  have nonneg (i) : 0 ≤ 144-u i^2 := by
    obtain ⟨hl,hh⟩ := hu i
    nlinarith
  have eq (i) : 144-u i^2 = 0 := by
    have bound := Finset.single_le_sum (f := fun i => 144-u i^2)
      (fun j _ => nonneg j) (Finset.mem_univ i)
    have := hu i
    have := he i
    by_cases h : u i = -12 ∨ u i = 12
    · rcases h with l|l <;> norm_num [l]
    have hl : -10 ≤ u i := by omega
    have hh : u i ≤ 10 := by omega
    nlinarith
  simp [eq] at total

#print axioms symmetricCross
#print axioms crossParity
#print axioms mod48
#print axioms fixedBudget
#print axioms energyGap
end Fiber13
