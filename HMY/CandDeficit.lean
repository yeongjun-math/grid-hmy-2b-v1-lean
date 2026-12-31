module

public import HMY.CandMass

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

namespace Candidate
variable (p : Candidate q A)
include p

lemma exception_weight (T : Finset X) :
    ∑ i ∈ T, errors A i ≤ 2*(#T:ℤ)+short A := by
  have h := sum_le_sum (s := T) (fun i _ => show errors A i ≤
    2 + max (errors A i-2) 0 by omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have ht := (weight_total (fun i => le_max_right (errors A i-2) 0) T).trans p.total_D.2.2
  have := p.pos
  omega

lemma neg_control :
    q*negMass q A ≤ ∑ i ∈ high q A, cp q A i + 2*negMass q A + short A := by
  have h := sum_le_sum (s := high q A) (fun i _ => c_upper p.sym q i)
  have := p.negative_sum
  have := p.exception_weight (high q A)
  have := high_count q A
  omega

/-- The cost of the positive deficits is already forced by the repeated side. -/
lemma pos_sq : ∑ i, (posW q A i)^2 ≤ 110*short A := by
  have h := weight_total (cp_nn q A) (high q A)
  rw [p.weighted_high,splitMass] at h
  linarith only [h,p.neg_control,p.total_D.2.1,p.highF,p.total_D.1,p.neg_max,p.pos]

lemma cp_sq : ∑ i, (cp q A i)^2 ≤ 10^4*q*short A := by
  have h := p.norm (posW q A)
  rw [← plusMass] at h
  have he : 0 ≤ plusMass q A := sum_nonneg (fun _ _ => pos_nn _ _ _)
  have hq := p.pos
  have hs := (sq_le_sq₀ he (by positivity)).mpr p.plus_max
  unfold cp
  linarith only [h,hs,mul_le_mul_of_nonneg_left p.pos_sq hq.le,
    mul_le_mul_of_nonneg_left p.total_D.1 hq.le,hq,sq_nonneg q]

lemma neg_refined : q*negMass q A ≤ 10^5*short A := by
  by_contra! hn
  have hq := p.pos
  have hl := p.total_D.1
  have hb : 0 < negMass q A := pos_of_mul_pos_right (by linarith only [hn,hl,hq]) hq.le
  have ht : q*negMass q A ≤ 2*∑ i ∈ high q A, cp q A i := by
    linarith only [hn,p.neg_control,mul_le_mul_of_nonneg_right p.large hb.le,hb,hl,hq]
  have he := (sq_le_sq₀ (mul_nonneg hq.le hb.le)
    ((mul_nonneg hq.le hb.le).trans ht)).mpr ht
  have hc := cs_on (high q A) (cp q A)
  have hu := mul_le_mul (high_count q A) p.cp_sq
    (sum_nonneg (fun i _ => sq_nonneg (cp q A i))) hb.le
  have hh : 0 < short A := by omega
  linarith only [he,hc,hu,mul_lt_mul_of_pos_right hn (mul_pos hq hb),
    show 0 ≤ negMass q A*q*short A by positivity]

lemma gap_refined : q*gaps q A ≤ 10^6*short A := by
  rw [gaps_ident,splitMass]
  linarith only [p.neg_refined,p.total_D.2.1,p.total_D.1,p.pos]

lemma few_defects : q*(#(defects q A):ℤ) ≤ 10^6*short A :=
  (mul_le_mul_of_nonneg_left (defect_count q A) p.pos.le).trans p.gap_refined

lemma c_abs :
    ∑ i, |c q A i| ≤ 102*q*gaps q A := by
  have hh (i : X) : |c q A i| ≤ load A (gap q A) i := by
    rw [sym_degree p.sym]
    exact abs_sum_le_sum_abs _ _
  apply le_trans (sum_le_sum fun i _ => hh i)
  rw [load_all,p.sym,gaps,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm (102*q)]
  exact mul_le_mul_of_nonneg_left (p.deg_bound i) (gap_nn q A i)

lemma defect_distance :
    ∑ i, |(#(miss A i):ℤ) - errors A i| ≤ 10^9*short A := by
  have hh (i : X) : |(#(miss A i):ℤ) - errors A i| ≤
      q * gap q A i + |c q A i| := by
    rw [p.signed,add_sub_cancel_right,gap]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_pos p.pos])
  have h := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_add_distrib,← mul_sum,← gaps] at h
  linarith only [h,p.c_abs,p.gap_refined,p.total_D.1,p.pos]

end Candidate

end Full

end
end HMY
