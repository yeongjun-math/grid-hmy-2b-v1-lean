module

public import HMY.LiftExchange

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

lemma plus_nn (C : Board X X) : nn (positive C) := fun _ _ => le_max_right _ _
lemma left_nn (hd : nn D) (C : Board X X) : nn (left C D) :=
  fun _ _ => sum_nonneg fun _ _ => hd _ _

lemma mix_nn (C : Board X X) : nn (mixed C) := fun i j =>
  mul_nonneg (left_nn (R_nn C) C i j) (left_nn (U_nn C) C i j)

namespace Tight
variable (p : Tight q C)
include p

lemma mixed_cap (y : X) : ∑ x, mixed C x y ≤ 80 := by
  let D : Wt X := fun a b => R C a y * U C b y
  have he (x : X) : box C D x = mixed C x y := by
    unfold box D mixed left
    simp_rw [← mul_sum,← sum_mul]
  have hh := p.count_inter (fun _ => 1) D
  simp_rw [he,one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
  have hy : ∑ t, U C t y = errors C y := by
    simp_rw [U_sym C _ y]
    exact p.same _
  have hx : ∑ t, R C t y = errors C y := by
    simp_rw [flip_R C _ y]
    rfl
  rw [hh]
  have hm : ∑ a, ∑ b, D a b * (#(C a ∩ C b):ℤ) ≤ ∑ a, ∑ b, D a b * 5 := by
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    by_cases h : a = b
    · subst b; simp [D,R_U]
    exact mul_le_mul_of_nonneg_left (p.code h) (mul_nonneg (R_nn C _ _) (U_nn C _ _))
  apply hm.trans
  simp only [← sum_mul,D,← mul_sum,hy,hx]
  nlinarith [er_nn C y,p.maxR y]

lemma plus_le (i j : X) : positive C i j ≤ left C (R C) i j ∧
    positive C i j ≤ left C (U C) i j := by
  unfold positive plus
  constructor
  · rw [rot]
    have := left_nn (R_nn C) C i j
    have := left_nn (R_nn C) C j i
    omega
  rw [p.rot_eq,rot]
  have := left_nn (U_nn C) C i j
  have := left_nn (U_nn C) C j i
  omega

lemma mixed_ge (i j : X) : positive C i j ^ 2 ≤ mixed C i j := by
  rw [sq]
  exact mul_le_mul (p.plus_le i j).1 (p.plus_le i j).2
    (plus_nn C i j) (left_nn (R_nn C) C i j)

lemma mixed_linear (i j : X) : positive C i j ≤ mixed C i j :=
  le_trans (by have := plus_nn C i j; by_cases h : positive C i j = 0
               · rw [h]; norm_num
               · nlinarith [show 1 ≤ positive C i j by omega]) (p.mixed_ge i j)

lemma plus_cap (j : X) : ∑ i, positive C i j ≤ 80 :=
  (sum_le_sum fun i _ => p.mixed_linear i j).trans (p.mixed_cap j)

lemma comp_le (a b : X) : 0 ≤ mul (R C) (U C) a b ∧ mul (R C) (U C) a b ≤ 4 := by
  refine ⟨sum_nonneg (fun t _ => mul_nonneg (R_nn C _ _) (U_nn C _ _)),?_⟩
  apply le_trans _ (p.maxR a)
  apply sum_le_sum
  intro t _
  rw [U]
  have := R_nn C a t
  split <;> simp [this]

lemma comp_diag (a : X) : mul (R C) (U C) a a = 0 := by
  apply sum_eq_zero
  intro t _
  rw [U_sym C t a,R_U]

lemma comp_weight : wt (mul (R C) (U C)) = ∑ i, errors C i ^ 2 := by
  have he (a : X) : row (mul (R C) (U C)) a = ∑ t, R C a t * errors C t := by
    unfold row mul
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← mul_sum,← p.same]; rfl
  unfold wt
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [flip_R C _ i,← sum_mul]
  rw [sq]
  rfl

lemma box_le (i : X) : box C (R C) i ≤ 64 := by
  rw [p.W_box]
  have hh (j : X) : (W C i j)^2 ≤ 8 * |W C i j| := by
    have := (size_here _ _ j).trans (p.W_bound i)
    nlinarith [sq_abs (W C i j),abs_nonneg (W C i j)]
  apply le_trans (sum_le_sum (fun t _ => hh t))
  rw [← mul_sum,← size]
  have := p.W_bound i
  omega

end Tight

end Lift

end
end HMY
