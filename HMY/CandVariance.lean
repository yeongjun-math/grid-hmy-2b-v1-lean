module

public import HMY.CandScarce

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

namespace Candidate
variable (p : Candidate q A)
include p

lemma touch_total (T : Finset X) :
    (q+1)*(#T:ℤ) - 202*q ≤ ∑ i, touch A T i := by
  have h := inter_swap A p.sym univ T
  simp only [inter_univ,deg_f q A,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have he : ∑ i ∈ T, f q A i ≤ 202*q :=
    (sum_le_sum (fun i _ => le_abs_self _)).trans
      ((weight_total (gap_nn q A) T).trans p.gap_total)
  unfold touch
  linarith only [he,h]

lemma touch_norm (T : Finset X) :
    ∑ i, (touch A T i)^2 ≤ (#T:ℤ)^2 + 4*q*(#T:ℤ) := by
  have h := p.norm (ind T)
  simp_rw [ind_sq,sum_ind,load_ind] at h
  exact h

lemma variance (T : Finset X) :
    ∑ i, (q*touch A T i - (#T:ℤ))^2 ≤ 410*q^3*(#T:ℤ) := by
  have he (i : X) : (q*touch A T i-(#T:ℤ))^2 =
      q^2*(touch A T i)^2 - 2*q*(#T:ℤ)*touch A T i + (#T:ℤ)^2 := by ring
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    p.order]
  have hq := p.pos
  have ht : 0 ≤ (#T:ℤ) := Int.natCast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (p.touch_total T)
      (show 0 ≤ 2*q*(#T:ℤ) by positivity),
    mul_le_mul_of_nonneg_left (p.touch_norm T) (sq_nonneg q),
    mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (sq_nonneg (#T:ℤ)),
    mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (show 0 ≤ q^2*(#T:ℤ) by positivity),
    show 0 ≤ q^3*(#T:ℤ) by positivity]

lemma restricted (T S : Finset X) :
    q^2 * ∑ y ∈ S, (touch A T y)^2 ≤
      820*q^3*(#T:ℤ) + 2*(#S:ℤ)*(#T:ℤ)^2 := by
  have he (i : X) (_ : i ∈ S) : q^2 * (touch A T i)^2 ≤
      2 * (q*touch A T i-(#T:ℤ))^2 + 2*(#T:ℤ)^2 := by
    linarith only [sq_nonneg (q*touch A T i - 2*(#T:ℤ))]
  have hh := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  linarith only [hh,(weight_total (fun i => sq_nonneg (q*touch A T i - (#T:ℤ))) S).trans
    (p.variance T)]

lemma rare_neighbors (T : Finset X) {w : ℤ} (hw : 1 ≤ w) (ht : q^2 ≤ w*(#T:ℤ)) :
    ∃ S : Finset X, (#S:ℤ) ≤ 2000*w*q ∧ ∀ i ∉ S, q ≤ 2*w*touch A T i := by
  let S := univ.filter (fun i => 2*w*touch A T i < q)
  refine ⟨S,?_,fun i hi => by simpa [S] using hi⟩
  have hq := p.pos
  have tw : 0 < w := by omega
  have t : 0 < (#T:ℤ) := pos_of_mul_pos_right ((pow_pos hq 2).trans_le ht) tw.le
  have he (i : X) (hi : i ∈ S) :
      (#T:ℤ)^2 ≤ 4 * (q*touch A T i-(#T:ℤ))^2 := by
    have hl := (mem_filter.mp hi).2
    have hh : 2*q*touch A T i ≤ (#T:ℤ) := by
      apply (mul_le_mul_iff_right₀ tw).mp
      linarith only [ht,mul_le_mul_of_nonneg_left hl.le hq.le]
    have hk : (#T:ℤ) ≤ 2*((#T:ℤ)-q*touch A T i) := by linarith only [hh]
    linarith only [(sq_le_sq₀ t.le (t.le.trans hk)).mpr hk]
  have hs := cost_of_set (fun i => show 0 ≤ 4*(q*touch A T i-(#T:ℤ))^2 by positivity) he
  rw [← mul_sum] at hs
  apply (mul_le_mul_iff_left₀ (pow_pos t 2)).mp
  linarith only [hs,p.variance T,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ q*(#T:ℤ) by positivity),
    show 0 ≤ w*q*(#T:ℤ)^2 by positivity]

end Candidate

end Full

end
end HMY
