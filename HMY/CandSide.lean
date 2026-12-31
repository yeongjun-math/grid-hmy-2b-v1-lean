module

public import HMY.CandTrimPairs

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Full
open Removal Lift
open Twin (Wt)
variable {C H Q : Board X X} {s i j k l m u v w x y z a b t : X}
variable {D E F M P V : Wt X} {T S L J B₀ : Finset X}
variable {e : ℤ}
set_option exponentiation.threshold 10000

def other (A : Board X X) (D : Wt X) : Wt X := R A + U A - D

lemma Side.nnD (h : Side A D) : nn D := by
  rcases h with rfl|rfl
  · exact R_nn _
  exact U_nn _

lemma Side.symD (h : Side A D) : Sym D := by
  rcases h with rfl|rfl
  · exact R_sym _
  exact U_sym _

lemma Side.diag (h : Side A D) (i : X) : D i i = 0 := by
  rcases h with rfl|rfl <;> simp [U]

lemma Side.tag_le (h : Side A D) (i j : X) : D i j ≤ tag A (i,j) := by
  rcases h with rfl|rfl
  · exact le_add_of_nonneg_right (U_nn A i j)
  exact le_add_of_nonneg_left (R_nn A i j)

lemma Side.alt (h : Side A D) : Side A (other A D) := by
  rcases h with rfl|rfl
  · exact Or.inr (add_sub_cancel_left _ _)
  exact Or.inl (add_sub_cancel_right _ _)

lemma Side.exclude (h : Side A D) (he : 0 < D i j) : other A D j i = 0 := by
  rw [h.alt.symD]
  rcases h with rfl|rfl
  · rw [other,add_sub_cancel_left]
    exact (mul_eq_zero.mp (R_U _ _ _)).resolve_left he.ne'
  rw [other,add_sub_cancel_right]
  exact (mul_eq_zero.mp (R_U _ _ _)).resolve_right he.ne'

lemma Side.row_bound (h : Side A D) (i : X) : row D i ≤ pressure A i := by
  apply sum_le_sum
  intro j _
  apply (h.tag_le i j).trans
  have := pairs_nn (tag A (i,j))
  unfold pairs at this; linarith only [this]

lemma Side.collapse (h : Side A D) (hi : i ≠ j) (x : X) :
    D x i + D x j ≤ row D x := by
  have hh : ({i,j}:Finset X) ⊆ univ := subset_univ _
  have he := weight_mono (h.nnD x) hh
  simpa [hi,row] using he

lemma Side.overlap (h : Side A D) (he : D j i = 0) (x : X) :
    D j x * (#(A x ∩ A i):ℤ) ≤ tag A (i,x)^2 + 2*tag A (j,x)^2 := by
  by_cases hi : i=x
  · subst x; rw [he,zero_mul]; positivity
  have hh := mul_le_mul (h.tag_le j x) ((R_le (G:=A) (Ne.symm hi)).trans
    (by rw [flip_R]; exact add_le_add_left (Side.tag_le (Or.inl rfl : Side A (R A)) i x) _ :
      R A x i + 1 ≤ tag A (i,x) + 1)) (Int.natCast_nonneg _) (tag_nn _ _)
  have hp := pairs_nn (tag A (j,x))
  unfold pairs at hp
  linarith only [hh,hp,sq_nonneg (tag A (i,x) - tag A (j,x)),sq_nonneg (tag A (i,x)),
    sq_nonneg (tag A (j,x))]

namespace Candidate
variable (p : Candidate q A)
include p

lemma balance (hd : Side A D) (hx : f q A x = 0) (hj : f q A j = 0) :
    rot A D x j = rot A (other A D) x j := by
  have h := p.comm_zero hx hj
  rcases hd with rfl|rfl
  · rw [other,add_sub_cancel_left]
    exact h
  rw [other,add_sub_cancel_right]
  exact h.symm

lemma overlap_count (hd : Side A D) (he : D j i = 0) :
    ∑ x ∈ A i, left A D x j ≤ pressure A i + 2*pressure A j := by
  simp_rw [left_sym hd.symD]
  change ∑ x ∈ A i, load A (D j) x ≤ _
  rw [load_sum,p.sym,pressure,pressure,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => hd.overlap he x

lemma cancel_count (hd : Side A D) (he : 0 < D i j) :
    ∑ x ∈ A i, left A (other A D) x j ≤ pressure A i + 2*pressure A j :=
  p.overlap_count hd.alt (hd.exclude he)

lemma transmit (hd : Side A D) (hx : f q A x = 0) (hj : f q A j = 0)
    (hi : x ∈ A i) : D i j ≤ left A D j x + left A (other A D) x j := by
  have hh := p.balance hd hx hj
  have h₁ := left_nn hd.alt.nnD A j x
  have h₂ : D i j ≤ left A D x j :=
    single_le_sum (f:=fun k => D k j) (fun k _ => hd.nnD k j) (p.swap hi)
  unfold rot at hh
  omega

end Candidate

end Full

end
end HMY
