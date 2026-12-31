module

public import HMY.CandMixed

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

lemma reverse (hi : i ∈ soft q A) :
    ∑ y ∈ smooth q A, left A (R A) y i ≤ (q+1)*errors A i + negMass q A := by
  apply le_trans (weight_total (fun y => left_nn (R_nn A) A y i) (smooth q A))
  have h₁ : ∑ y, left A (R A) y i = ∑ t, R A i t * (#(A t):ℤ) := by
    simp_rw [left_sym (R_sym A)]
    change ∑ y, load A (R A i) y = _
    rw [load_all,p.sym]
  rw [h₁,errors,mul_sum,negMass,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have h := (mem_filter.mp hi).2.2
  have h₂ : R A i t ≤ errors A i := nn.row_le (R_nn A) _ _
  have h₃ := R_nn A i t
  rw [deg_f q A t]
  rcases (show R A i t = 0 ∨ R A i t = 1 by omega) with e|e <;>
    rw [e] <;> unfold negW <;> norm_num
  omega

lemma ahead (hi : i ∈ soft q A) : ∑ y ∈ smooth q A, left A (trim A) i y =
    2*(q+1) - load A (dropped q A) i := by
  have he := (mem_filter.mp hi).2.1
  have hd := deg_f q A i
  rw [he] at hd
  unfold left load dropped
  rw [sum_comm,sum_sub_distrib,sum_const,nsmul_eq_mul,hd]
  ring

lemma per_pair (hi : i ∈ soft q A) (hy : y ∈ smooth q A) :
    left A (trim A) i y - left A (R A) y i ≤
      left A (trim A) i y * left A (U A) i y := by
  have h₁ := left_nn (R_nn A) A y i
  have h₂ := left_nn (U_nn A) A i y
  have h₃ := left_nn (trim_nn A) A i y
  by_cases h : left A (U A) i y = 0
  · have hh := p.comm_zero (mem_filter.mp hi).2.1 (mem_filter.mp hy).2.1
    rw [rot,rot] at hh
    have := left_nn (U_nn A) A y i
    have : left A (trim A) i y ≤ left A (R A) i y :=
      sum_le_sum fun _ _ => trim_le _ _ _
    rw [h,mul_zero]
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ left A (U A) i y by omega) h₃
  omega

lemma inequality :
    (q+1)*(short A - 2*(#(defects q A):ℤ)) ≤
      4*(Fintype.card X:ℤ) + 4*short A + (∑ i ∈ soft q A, load A (dropped q A) i)
        + short A * negMass q A := by
  have he (i : X) (hi : i ∈ soft q A) : (q+1)*(2-errors A i) ≤
      paid q A i + load A (dropped q A) i + negMass q A := by
    have h := sum_le_sum (s:=smooth q A) fun y hy => p.per_pair hi hy
    rw [sum_sub_distrib,p.ahead hi,← paid] at h
    linarith only [h,p.reverse hi]
  have hh := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hq := p.pos
  linarith only [hh,p.all_paid,mul_le_mul_of_nonneg_left p.soft_mass (show 0 ≤ q+1 by omega),
    mul_le_mul_of_nonneg_right p.soft_count (negMass_nn q A)]

lemma short_bound (hd : 10^200*short A ≤ q^2) :
    10^60*(short A - 4*q) ≤ q := by
  have hq := p.large
  have ht := p.total_D.1
  have ha : 0 ≤ short A := by omega
  have hb : 10^70*negMass q A ≤ q := by
    apply (mul_le_mul_iff_right₀ p.pos).mp
    linarith only [p.neg_refined,hd,ha]
  have h₁ := p.inequality
  rw [p.order] at h₁
  have h₂ : 10^60*(q*short A - 4*q^2) ≤ q*short A / 10 := by
    have h₃ := mul_le_mul_of_nonneg_right hq ha
    have h₅ := p.few_defects
    have h₆ : (#(defects q A):ℤ) ≤ q*(#(defects q A):ℤ) := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
        (Int.natCast_nonneg (#(defects q A)))
    have hh : 10 * (10^60*(q*short A - 4*q^2)) ≤ q*short A := by
      linarith only [h₁,ht,hq,ha,h₃,h₅,h₆,p.drop_small hd,mul_le_mul_of_nonneg_left hb ha]
    omega
  have hh : short A ≤ 5*q := by
    apply (mul_le_mul_iff_right₀ p.pos).mp
    have h : 10 * (10^60*(q*short A - 4*q^2)) ≤ q*short A := by omega
    linarith only [h,sq_nonneg q]
  apply (mul_le_mul_iff_right₀ p.pos).mp
  have h : 10 * (10^60*(q*short A - 4*q^2)) ≤ q*short A := by omega
  linarith only [h,mul_le_mul_of_nonneg_left hh p.pos.le,sq_nonneg q]

end Candidate
end Full
end
end HMY
