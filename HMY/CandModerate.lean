module

public import HMY.CandBridgeCompare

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


def moderate (q : ℤ) (A : Board X X) : Wt X :=
  fun i j => if row (R A) i ≤ 2*(1+|c q A i|) then R A i j else 0
def rejected (q : ℤ) (A : Board X X) : Wt X := R A - moderate q A

lemma moderate_bounds (q : ℤ) (A : Board X X) (i j : X) :
    0 ≤ moderate q A i j ∧ moderate q A i j ≤ R A i j := by
  unfold moderate; split <;> have := R_nn A i j <;> omega
lemma moderate_nn (q : ℤ) (A : Board X X) : nn (moderate q A) :=
  fun i j => (moderate_bounds q A i j).1
lemma rejected_nn (q : ℤ) (A : Board X X) : nn (rejected q A) :=
  fun i j => sub_nonneg.mpr (moderate_bounds q A i j).2
lemma moderate_cap (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :
    ∑ j ∈ S, moderate q A i j ≤ 2*(1+|c q A i|) := by
  by_cases h : row (R A) i ≤ 2*(1+|c q A i|)
  · simp only [moderate,ite_eq_left h]
    exact (stripe_le (R_nn A) S i).trans h
  simp only [moderate,ite_eq_right h,sum_const_zero]
  linarith only [abs_nonneg (c q A i)]

namespace Settled
variable (p : Settled q r d A S)
include p

lemma span_column (j : X) :
    ∑ i ∈ univ \ S, touch A S i * line A i j ≤ 2*r*q := by
  have hh (i : X) (_ : i ∈ S) :
      block A (univ \ S) (line A) i j ≤ 1 + (if j=i then 2*q else 0) := by
    rw [block_line p.plain]
    by_cases h : j=i
    · subst i
      rw [meetOn,inter_self,ite_eq_left rfl,← touch]
      linarith only [p.touch_le (univ \ S) j]
    have he := p.clean.meet p.plain i j
    rw [meetOff,ite_eq_right (Ne.symm h)] at he
    simpa [h] using he
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq,← col,block_col p.plain] at he
  split at he <;> linarith only [he,p.width,p.pos,mul_le_mul_of_nonneg_right p.big p.pos.le]

lemma c_toll :
    ∑ i ∈ univ \ S, touch A S i * |c q A i| ≤ 408*r*q^2 := by
  have he (i : X) (_ : i ∈ univ \ S) :
      touch A S i * |c q A i| ≤ ∑ j, touch A S i * line A i j * gap q A j := by
    simp only [mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (touch_nn A _ _)
    rw [sym_degree p.sym,load]
    unfold line
    rw [inc_sum,univ_inter]
    exact abs_sum_le_sum_abs _ _
  have hh := sum_le_sum he
  rw [sum_comm] at hh
  have hl (j : X) (_ : j ∈ univ) :
      ∑ i ∈ univ \ S, touch A S i * line A i j * gap q A j ≤ 2*r*q * gap q A j := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (p.span_column j) (gap_nn q A j)
  have hv := sum_le_sum hl
  rw [← mul_sum,← gaps] at hv
  linarith only [hh,hv,mul_le_mul_of_nonneg_left p.gap_total
    (show 0 ≤ 2*r*q by have := p.rp; have := p.pos; positivity)]

lemma moderate_mass :
    tile (block A (univ \ S) (moderate q A)) S S ≤ 820*r*q^2 := by
  rw [← col_tile]
  simp_rw [block_col p.plain]
  rw [sum_comm]
  have ht (i : X) (_ : i ∈ univ \ S) :
      ∑ j ∈ S, touch A S i * moderate q A i j ≤
        2*touch A S i + 2*(touch A S i * |c q A i|) := by
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (moderate_cap q A S i) (touch_nn A S i)]
  have he := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  linarith only [he,p.c_toll,p.b_total]

end Settled

end Full

end
end HMY
