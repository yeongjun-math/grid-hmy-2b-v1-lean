module

public import HMY.CandTensorCost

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

lemma front_reserve :
    ∑ j ∈ S, ∑ i ∈ univ \ S, reserve q A S i * front A (U A) i j ≤ 2*r^2*q^2 := by
  rw [sum_comm]
  apply le_trans _ ((weight_total (fun i => sq_nonneg (touch A S i)) (univ \ S)).trans p.b_sq)
  apply sum_le_sum; intro i hi
  rw [← mul_sum,reserve_eq,p.complete hi,zero_add,sq]
  apply mul_le_mul_of_nonneg_left _ (touch_nn A S i)
  change stripe (front A (U A)) S i ≤ _
  rw [stripe_front]
  simpa only [touch] using stripe_U_cap A (A i ∩ S) i

lemma front_weight :
    ∑ j ∈ S, col (R A) (univ \ S) j *
      (∑ i ∈ univ \ S, reserve q A S i * front A (U A) i j) ≤ 420*r^2*d*q^3 := by
  have h (j : X) (_ : j ∈ S) : col (R A) (univ \ S) j *
      (∑ i ∈ univ \ S, reserve q A S i * front A (U A) i j) ≤
      210*d*q*(∑ i ∈ univ \ S, reserve q A S i * front A (U A) i j) := by
    rw [col_eq (R_sym A)]
    exact mul_le_mul_of_nonneg_right ((stripe_le (R_nn A) _ _).trans (p.t_cap j))
      (sum_nonneg fun _ _ => mul_nonneg (p.roomy _) (front_nn A (U_nn A) _ _))
  have hh := sum_le_sum h
  rw [← mul_sum] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left p.front_reserve (show 0 ≤ 210*d*q by
    have := p.dp; have := p.pos; positivity)]

lemma internal_U (h : Jump q r d e) :
    100*innerOn (centered q A S) (block A (univ \ S) (U A)) (univ \ S) S ≤ e*q^3 := by
  have he := p.mean_inner (univ \ S) (U_nn A) (fun j _ i _ _ => R_U A i j)
  have h₁ := p.back_weight
  simp only [back,Pi.sub_apply,mul_sub,sum_sub_distrib] at h₁
  linarith only [he,h₁,p.front_weight,h.more₃ (i:=1) (by decide),
    h.more₃ (i:=2) (by decide),mul_pos h.ep (pow_pos p.pos 3)]

lemma centered_sum (j : X) :
    col (centered q A S) (univ \ S) j =
      (q+(#S:ℤ))*col (R A) (univ \ S) j -
        (q+1)*∑ i ∈ univ \ S, reserve q A S i * R A i j := by
  rw [col]
  simp only [centered,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [← col,p.loss_of_mean]
  have ht := size_cut S
  rw [p.order] at ht
  linarith only [congrArg (· * col (R A) (univ \ S) j) ht]

lemma constant_f (h : Jump q r d e) :
    -innerOn (centered q A S) (fun _ j => f q A j) (univ \ S) S ≤ e*q^3 := by
  let L := univ \ S
  have hh (j : X) (_ : j ∈ S) :
      -(∑ i ∈ L, centered q A S i j * f q A j) ≤
        (q+(#S:ℤ))*d*col (R A) L j +
        (q+1)*(f q A j * ∑ i ∈ L, reserve q A S i * R A i j) := by
    rw [← sum_mul,← col,p.centered_sum]
    have he := mul_le_mul_of_nonneg_right (abs_le.mp (p.cap j)).1
      (mul_nonneg (add_nonneg p.pos.le (Int.natCast_nonneg #S)) (col_nn (R_nn A) L j))
    unfold L at *
    linarith only [he]
  have ht := sum_le_sum hh
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,← mul_sum,col_tile,sum_comm (s:=S) (t:=L)] at ht
  have hu := mul_le_mul_of_nonneg_right ((tile_R_le A L S).trans (p.areaR _ _))
    (mul_nonneg (add_nonneg p.pos.le (Int.natCast_nonneg #S)) h.dp.le)
  have hv := mul_le_mul_of_nonneg_right p.width (mul_nonneg p.dp.le (sq_nonneg q))
  have hx := mul_le_mul_of_nonneg_left
    (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 100))
      (p.f_weight h)) (show 0 ≤ q+1 by have := p.pos; omega)
  unfold L at *
  unfold innerOn
  linarith only [ht,hu,hv,hx,mul_le_mul_of_nonneg_right (show 1 ≤ q from p.pos)
    (mul_nonneg h.ep.le (sq_nonneg q)),h.more₃ (i:=1) (by decide),
    h.more₃ (i:=0) (by decide),mul_pos h.ep (pow_pos p.pos 3)]

end Settled

end Full

end
end HMY
