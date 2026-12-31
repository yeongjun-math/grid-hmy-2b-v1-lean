module

public import HMY.CandProjector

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
variable {d e r n b₀ a₀ c₀ : ℤ} {Z I K S₀ T₀ L₀ W₁ : Finset X}
set_option exponentiation.threshold 10000


namespace Settled
variable (p : Settled q r d A S)
include p

lemma mean_column (J : Finset X) (hd : nn D) (j : X)
    (hz : ∀ i ∈ univ \ S, i ∈ J → R A i j * D i j = 0) :
    ∑ i ∈ univ \ S, block A (univ \ S) (R A) i j * block A J D i j ≤
      col (R A) (univ \ S) j * col D J j := by
  rw [block_pair p.plain,col,col,sum_mul_sum]
  apply sum_le_sum; intro a ha
  apply sum_le_sum; intro b hb
  by_cases h : a=b
  · subst b; rw [hz a ha hb,mul_zero]
  have ht := p.clean.meet p.plain a b
  rw [meetOff,ite_eq_right h] at ht
  exact mul_le_of_le_one_left (mul_nonneg (R_nn _ _ _) (hd b j)) ht

lemma loss_of_mean (J : Finset X) (D : Wt X) (j : X) :
    col (block A J D) (univ \ S) j =
      (q+1)*col D J j - ∑ a ∈ J, reserve q A S a * D a j := by
  rw [block_col p.plain,col,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  rw [reserve]; ring

lemma mean_inner (J : Finset X) (hd : nn D)
    (hz : ∀ j ∈ S, ∀ i ∈ univ \ S, i ∈ J → R A i j * D i j = 0) :
    innerOn (centered q A S) (block A J D) (univ \ S) S ≤
      ∑ j ∈ S, col (R A) (univ \ S) j * ∑ a ∈ J, reserve q A S a * D a j := by
  rw [center_inner,innerOn,sum_comm,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  rw [p.loss_of_mean]
  linarith only [mul_le_mul_of_nonneg_left (p.mean_column J hd j (hz j hj))
    (by have := p.pos; omega : 0 ≤ q+1)]

lemma sum_F : 100*(∑ i ∈ S, reserve q A S i) ≤ d*q := by
  apply p.scale.cost_le (i:=4) (by decide)
  have hc := (cs_on S (reserve q A S)).trans (mul_le_mul p.width p.F_sq
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_pos p.rp p.pos).le)
  linarith only [hc,mul_le_mul_of_nonneg_right p.big (show 0 ≤ r^3*q^3 by
    have := p.rp; have := p.pos; positivity),sq_nonneg (∑ i ∈ S, reserve q A S i)]

lemma line_U :
    innerOn (centered q A S) (block A S (U A)) (univ \ S) S ≤ d*q^3 := by
  have hz := p.mean_inner S (U_nn A)
    (fun _ _ _ hi h => ((mem_sdiff.mp hi).2 h).elim)
  have he (j : X) (_ : j ∈ S) :
      col (R A) (univ \ S) j * ∑ a ∈ S, reserve q A S a * U A a j ≤
        col (R A) (univ \ S) j * ∑ a ∈ S, reserve q A S a :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
      mul_le_of_le_one_right (p.roomy a) (unit_U A a j)) (col_nn (R_nn A) _ _)
  have ht := sum_le_sum he
  rw [← sum_mul,col_tile] at ht
  have hh := mul_le_mul ((tile_R_le A (univ \ S) S).trans (p.areaR _ _)) p.sum_F
    (show 0 ≤ 100*∑ i ∈ S, reserve q A S i from mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => p.roomy _)) (by positivity)
  linarith only [hz,ht,hh,mul_pos p.dp (pow_pos p.pos 3)]

end Settled

end Full

end
end HMY
