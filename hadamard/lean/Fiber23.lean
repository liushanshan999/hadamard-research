import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Fiber23

variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Sites (G : Type) := Fin 2 × G
def shift (h : G) : Sites G ≃ Sites G where
  toFun x := (x.1, x.2+h)
  invFun x := (x.1, x.2-h)
  left_inv x := by simp
  right_inv x := by simp

def dot (f g : Sites G → ℤ) (h : G) := ∑ x, f x * g (shift h x)
def mix (e b : Sites G → ℤ) (h : G) := dot b e h + dot e b h
def word (e b : Sites G → ℤ) (k : ℤ) (x : Sites G) := e x + k*b x

theorem expand (e b : Sites G → ℤ) (k : ℤ) (h : G) :
    dot (word e b k) (word e b k) h = dot e e h + k * mix e b h + k^2 * dot b b h := by
  unfold dot word mix
  simp only [dot, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem total (b : Sites G → ℤ) :
    (∑ h, dot b b h) = (∑ x, b (0,x))^2 + (∑ x, b (1,x))^2 := by
  unfold dot
  rw [Finset.sum_comm]
  have hh (x : Sites G) : (∑ h, b x * b (shift h x)) = b x * ∑ y, b (x.1,y) := by
    rw [← Finset.mul_sum]
    let r : G ≃ G := ⟨fun h => x.2+h, fun y => y-x.2,
      fun h => by simp, fun y => by simp⟩
    exact congrArg (b x * ·) (r.sum_comp (fun y => b (x.1,y)))
  simp only [hh, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_mul, sq]

theorem seven (a b : ℤ) : a^2 + b^2 ≠ 7 := by
  have q (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rcases Int.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      rw [show x^2 = 4*t^2 by rw [ht]; ring]
      omega
    · right
      rw [show x^2 = 4*(t^2+t)+1 by rw [ht]; ring]
      omega
  have := q a
  have := q b
  omega

theorem curvature (v : Sites G → ℤ) (h : G) :
    0 ≤ 6 * dot v v 0 - 8 * dot v v h + 2 * dot v v (h+h) := by
  have hp : 0 ≤ ∑ x, (v x - 2*v (shift h x) + v (shift (h+h) x))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs (x : Sites G) : shift h (shift h x) = shift (h+h) x := by simp [shift, add_assoc]
  have eq : (∑ x, (v x - 2*v (shift h x) + v (shift (h+h) x))^2) =
      dot v v 0 + 4*(∑ x, v (shift h x)^2) + (∑ x, v (shift (h+h) x)^2) -
      4*dot v v h - 4*(∑ x, v (shift h x) * v (shift (h+h) x)) + 2*dot v v (h+h) := by
    unfold dot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [show shift (0:G) x = x by simp [shift]]
    ring
  have e1 (t : G) : (∑ x, v (shift t x)^2) = dot v v 0 := by
    simpa [dot, shift, sq] using (shift t).sum_comp (fun x => v x * v x)
  have e2 : (∑ x, v (shift h x) * v (shift (h+h) x)) = dot v v h := by
    simpa only [dot, hs] using (shift h).sum_comp (fun x => v x * v (shift h x))
  rw [eq, e1, e1, e2] at hp
  linarith

variable (e b : Sites G → ℤ)
    (he : ∀ x, e x = -1 ∨ e x = 1)
    (hb : ∀ x, b x = -1 ∨ b x = 0 ∨ b x = 1)

include he hb in
theorem crossBound (h : G) :
    -(2 * dot b b 0) ≤ mix e b h ∧ mix e b h ≤ 2 * dot b b 0 ∧
    (mix e b h = 2 * dot b b 0 → ∀ x, b x ≠ 0 → e (shift h x) = b x) := by
  let d (x : Sites G) := b x * b x + b (shift h x) * b (shift h x)
  let c (x : Sites G) := b x * e (shift h x) + e x * b (shift h x)
  have hd : (∑ x, d x) = 2 * dot b b 0 := by
    have ht := (shift h).sum_comp (fun x => b x * b x)
    unfold d
    rw [Finset.sum_add_distrib, ht]
    simp [dot, shift, two_mul]
  have hc : (∑ x, c x) = mix e b h := by simp [c, mix, dot, Finset.sum_add_distrib]
  have bound (x : Sites G) : -d x ≤ c x ∧ c x ≤ d x ∧
      (c x = d x → b x ≠ 0 → e (shift h x) = b x) := by
    unfold d c
    rcases he x with hx|hx <;> rcases he (shift h x) with hy|hy <;>
      rcases hb x with h1|h1|h1 <;> rcases hb (shift h x) with h2|h2|h2 <;>
      norm_num [hx,hy,h1,h2]
  rw [← hd, ← hc, ← Finset.sum_neg_distrib]
  refine ⟨Finset.sum_le_sum (fun x _ => (bound x).1),
    Finset.sum_le_sum (fun x _ => (bound x).2.1), ?_⟩
  intro hsum x
  have hzero : ∑ y, (d y - c y) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have heq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => sub_nonneg.mpr (bound y).2.1)).mp hzero x (Finset.mem_univ x)
  exact (bound x).2.2 (sub_eq_zero.mp heq).symm

include he hb in
theorem impossible (size : Fintype.card G = 75) (odd : ∀ h : G, h ≠ 0 → h+h ≠ 0)
    (hz : dot (word e b 22) (word e b 22) 0 = 3406)
    (ht : ∀ h : G, h ≠ 0 → dot (word e b 22) (word e b 22) h = -46) : False := by
  have ee : dot e e 0 = 150 := by
    have hs (x : Sites G) : e x * e x = 1 := by rcases he x with a|a <;> norm_num [a]
    simp [dot, shift, hs, Sites, Fintype.card_prod, size]
  have bd (h : G) : -150 ≤ dot e e h ∧ dot e e h ≤ 150 := by
    have one (x : Sites G) : -1 ≤ e x * e (shift h x) ∧ e x * e (shift h x) ≤ 1 := by
      rcases he x with a|a <;> rcases he (shift h x) with z|z <;> norm_num [a,z]
    have lo := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (one x).1)
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (one x).2)
    simpa [dot, Sites, Fintype.card_prod, size] using And.intro lo hi
  rw [expand, ee] at hz
  have c0 := crossBound e b he hb 0
  have bb : dot b b 0 = 7 := by omega
  let v := word e b 2
  have vv : dot v v 0 = 166 := by unfold v; rw [expand]; omega
  have lag (h : G) (hn : h ≠ 0) :
      (dot b b h = 0 ∧ dot v v h ≤ 114) ∨
      (dot b b h = -1 ∧ dot v v h = 154 ∧ ∀ x, b x ≠ 0 → e (shift h x) = b x) := by
    have eq := ht h hn
    rw [expand] at eq
    obtain ⟨cl,cu,ce⟩ := crossBound e b he hb h
    have := bd h
    unfold v
    rw [expand]
    by_cases h0 : dot b b h = 0
    · left; omega
    · right; exact ⟨by omega, by omega, ce (by omega)⟩
  have neg : ∃ h : G, h ≠ 0 ∧ dot b b h = -1 := by
    by_contra no
    classical
    have allzero (h : G) : dot b b h = if h = 0 then 7 else 0 := by
      split
      · subst h; exact bb
      · rename_i hn
        rcases lag h hn with ⟨hh,_⟩ | ⟨hh,_⟩
        · exact hh
        · exact (no ⟨h,hn,hh⟩).elim
    have eq := total b
    simp only [allzero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at eq
    exact seven _ _ eq.symm
  obtain ⟨h,hn,hm⟩ := neg
  rcases lag h hn with ⟨h0,_⟩ | ⟨_,hv,match1⟩
  · omega
  rcases lag (h+h) (odd h hn) with ⟨_,hu⟩ | ⟨_,_,match2⟩
  · have := curvature v h
    omega
  have pos : 0 ≤ dot b b h := by
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : b x = 0
    · simp [hx]
    by_cases hy : b (shift h x) = 0
    · simp [hy]
    have hh := match1 (shift h x) hy
    rw [show shift h (shift h x) = shift (h+h) x by simp [shift, add_assoc],
        match2 x hx] at hh
    rw [← hh]
    exact mul_self_nonneg _
  omega

variable {Z : Type} [AddCommGroup Z] [Fintype Z]

def raw (f : Sites G → Z → ℤ) (h : G) (t : Z) :=
  ∑ x, ∑ z, f x z * f (shift h x) (z+t)

theorem compress (f : Sites G → Z → ℤ) (h : G) :
    ∑ t, raw f h t = dot (fun x => ∑ z, f x z) (fun x => ∑ z, f x z) h := by
  unfold raw dot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum]
  let r : Z ≃ Z := ⟨fun t => z+t, fun t => t-z,
    fun t => by simp, fun t => by simp⟩
  exact congrArg (f x z * ·) (r.sum_comp (f (shift h x)))

theorem noPair [DecidableEq Z] (size : Fintype.card G = 75)
    (odd : ∀ h : G, h ≠ 0 → h+h ≠ 0)
    (f : Sites G → Z → ℤ) (sign : ∀ x z, f x z = -1 ∨ f x z = 1)
    (partition : Unit ⊕ (Fin 2 × Fin 11) ≃ Z)
    (fixed : ∀ x i j, f x (partition (.inr (i,j))) = f x (partition (.inr (i,0))))
    (origin : raw f 0 0 = 3450)
    (lags : ∀ h t, h ≠ 0 ∨ t ≠ 0 → raw f h t = -2) : False := by
  let a (x : Sites G) := f x (partition (.inl ()))
  let c (x : Sites G) (i : Fin 2) := f x (partition (.inr (i,0)))
  let u (x : Sites G) := (c x 0 + c x 1) / 2
  have ha (x : Sites G) : a x = -1 ∨ a x = 1 := sign x _
  have hc (x : Sites G) (i : Fin 2) : c x i = -1 ∨ c x i = 1 := sign x _
  have hu (x : Sites G) : u x = -1 ∨ u x = 0 ∨ u x = 1 := by
    unfold u
    rcases hc x 0 with h|h <;> rcases hc x 1 with g|g <;> norm_num [h,g]
  have row : (fun x => ∑ z, f x z) = word a u 22 := by
    funext x
    rw [← partition.sum_comp (f x), Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, Fintype.sum_prod_type, fixed, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, nsmul_eq_mul, Nat.cast_ofNat]
    change a x + (11 * c x 0 + 11 * c x 1) = a x + 22 * ((c x 0 + c x 1) / 2)
    rcases hc x 0 with h|h <;> rcases hc x 1 with g|g <;> omega
  have card : Fintype.card Z = 23 := by
    rw [← Fintype.card_congr partition]
    simp [Fintype.card_sum, Fintype.card_prod]
  apply impossible a u ha hu size odd
  · have hz (t : Z) : raw f 0 t = (if t = 0 then 3452 else 0) - 2 := by
      split
      · subst t; omega
      · rename_i hn
        exact lags 0 t (.inr hn)
    rw [← row, ← compress]
    simp [hz, Finset.sum_sub_distrib, card]
  · intro h hn
    rw [← row, ← compress]
    simp [fun t => lags h t (.inl hn), card]

#print axioms expand
#print axioms total
#print axioms seven
#print axioms curvature
#print axioms crossBound
#print axioms impossible
#print axioms compress
#print axioms noPair
end Fiber23
