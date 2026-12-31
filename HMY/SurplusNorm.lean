module

public import HMY.Surplus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal


/-- Cauchy--Schwarz in a form useful for a restricted rectangle of entries. -/
lemma matrix_cs (s : Finset X) (t : Finset Y) (D E : X → Y → ℤ) :
    (∑ i ∈ s, ∑ j ∈ t, D i j * E i j)^2 ≤
      (∑ i ∈ s, ∑ j ∈ t, (D i j)^2) * (∑ i ∈ s, ∑ j ∈ t, (E i j)^2) := by
  simpa only [sum_product] using
    sum_mul_sq_le_sq_mul_sq (s ×ˢ t) (fun z => D z.1 z.2) (fun z => E z.1 z.2)

lemma cs_root {a b : ℤ} (hb : 0 ≤ b) (ha : a^2 ≤ b^2) : a ≤ b :=
  (le_abs_self a).trans (by simpa [abs_of_nonneg hb] using sq_le_sq.mp ha)

lemma rank_one (D : X → X → ℤ) (W : X → ℤ) {z : ℤ} (hz : 0 ≤ z)
    (hD : ∑ i, ∑ j, (D i j)^2 ≤ z^2) :
    ∑ i, ∑ j, D i j * (W i * W j) ≤ z * ∑ i, (W i)^2 := by
  apply cs_root (by have : 0 ≤ ∑ i, (W i)^2 := sum_nonneg fun _ _ => sq_nonneg _
                    positivity)
  refine (matrix_cs univ univ D (fun i j => W i * W j)).trans ?_
  rw [mul_pow]
  have he : ∑ i, ∑ j, (W i * W j)^2 = (∑ i, (W i)^2)^2 := by
    simp_rw [mul_pow,← mul_sum,← sum_mul]
    rw [sq (∑ i, (W i)^2)]
  rw [he]
  exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)

lemma via_load (g : Plain G) (p : X → ℤ) :
    ∑ i, (load G p i)^2 = ∑ x, ∑ y, (#(G x ∩ G y):ℤ) * (p x * p y) := by
  simp_rw [sq]
  rw [load_swap G p (load G p),g.sym]
  apply sum_congr rfl
  intro x _
  change p x * (∑ i ∈ G x, load G p i) = _
  rw [load_sum,g.sym,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [inter_comm]
  ring

def errorGram (q : ℤ) (G : Board X X) (x y : X) :=
  (#(G x ∩ G y):ℤ) - 1 - (if x=y then q else 0)

lemma error_sq (q : ℤ) (G : Board X X) (x y : X) :
    (errorGram q G x y)^2 = (if x=y then (f q G x)^2 else 0) +
      (if y ∈ miss G x then (1:ℤ) else 0) + (R G x y)^2 := by
  by_cases h : x=y
  · subst y; simp [errorGram,f]; ring
  by_cases he : G x ∩ G y = ∅
  · simp [errorGram,R,h,Ne.symm h,he]
  have ht := card_pos.mpr (ne_empty_iff_nonempty.mp he)
  simp only [errorGram,R,h,mem_miss,he,and_false,ite_false,
    max_eq_left (by omega : 0 ≤ (#(G x ∩ G y):ℤ)-1)]
  ring

lemma error_total (g : Plain G) (sz : (Fintype.card X:ℤ) = q^2+q+1+h) :
    ∑ i, ∑ j, (errorGram q G i j)^2 =
      h * (Fintype.card X:ℤ) + (2*q+1)*deficit q G + #(squares G) := by
  rw [← signed_energy g sz]
  simp_rw [error_sq,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
  simp [sum_boole,miss]

lemma norm_signed (g : Plain G) (q : ℤ) {z : ℤ} (hz : 0 ≤ z)
    (hD : ∑ i, ∑ j, (errorGram q G i j)^2 ≤ z^2) (p : X → ℤ) :
    ∑ i, (load G p i)^2 ≤ (∑ i, p i)^2 + (q+z) * ∑ i, (p i)^2 := by
  have he (x y : X) : (#(G x ∩ G y):ℤ) * (p x * p y) = p x*p y +
      (if x=y then q*(p x)^2 else 0) + errorGram q G x y * (p x * p y) := by
    unfold errorGram
    by_cases h : x=y
    · subst y; simp; ring
    · simp [h]; ring
  rw [via_load g]
  simp_rw [he,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
  simp_rw [← mul_sum,← sum_mul]
  have hr := rank_one _ p hz hD
  linarith only [hr]

def spread (G : Board X X) (p : X → ℤ) (i : X) :=
  (load G p i)^2 - load G (fun x => (p x)^2) i

lemma norm_spread (g : Plain G) {p : X → ℤ} (hp : ∀ x, 0 ≤ p x)
    {z : ℤ} (hz : 0 ≤ z) (hD : (#(squares G):ℤ) ≤ z^2) :
    ∑ i, spread G p i ≤ (∑ i, p i)^2 + z * ∑ i, (p i)^2 := by
  have he (x y : X) : (#(G x ∩ G y):ℤ) * (p x * p y) ≤ p x*p y +
      (if x=y then (p x)^2 * (#(G x):ℤ) else 0) + R G x y * (p x * p y) := by
    by_cases h : x=y
    · subst y; simp; nlinarith
    · rw [ite_eq_right h]
      linarith only [mul_le_mul_of_nonneg_right (R_le (G:=G) h) (mul_nonneg (hp x) (hp y))]
  have hs := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => he x y
  simp_rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← mul_sum,← sum_mul] at hs
  unfold spread
  rw [sum_sub_distrib,via_load g,load_all,g.sym]
  linarith only [hs,rank_one (R G) p hz ((R_sq g).trans hD)]

lemma spread_nn {p : X → ℤ} (hp : ∀ x, 0 ≤ p x) (G : Board X X) (i : X) :
    0 ≤ spread G p i := by
  rw [spread,sub_nonneg,sq]
  unfold load
  rw [sum_mul]
  exact sum_le_sum fun x hx => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun y _ => hp y) hx) (hp x)


end Removal

end
end HMY
