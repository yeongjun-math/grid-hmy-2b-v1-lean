module

public import HMY.CandDiagBounds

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

lemma US (h : Jump q r d e) :
    area (tp (block A (univ \ S) (U A))) (univ \ S) S ≤ 12*e*q^2 := by
  rw [area_tp]
  have ht := block_bound p.plain (U_nn A) (le_refl 0) p.areaLL S (univ \ S)
  linarith only [ht,(p.L_columns (univ \ S)).2,p.diagU h (univ \ S) (univ \ S),
    h.more₂ (i:=1) (by decide),mul_pos h.ep (pow_pos p.pos 2)]

lemma UD (h : Jump q r d e) :
    area (tp (block A S (U A))) (univ \ S) S ≤ 12*e*q^2 := by
  rw [area_tp]
  have ht := block_bound p.plain (U_nn A) h.ep.le (p.areaSS.trans h.reserve) S (univ \ S)
  linarith only [ht,(p.L_columns S).2,p.diagU h S (univ \ S),
    mul_le_mul_of_nonneg_left (p.areaU S (univ \ S)) h.ep.le,
    h.more₂ (i:=1) (by decide),mul_pos h.ep (pow_pos p.pos 2)]

lemma TD (h : Jump q r d e) :
    area (tp (block A S (R A))) (univ \ S) S ≤ 12*e*q^2 := by
  rw [area_tp]
  have ht := block_bound p.plain (R_nn A) h.ep.le (p.areaSS.trans h.reserve) S (univ \ S)
  linarith only [ht,(p.L_columns S).1,p.diagR h S (univ \ S),
    mul_le_mul_of_nonneg_left (p.areaR S (univ \ S)) h.ep.le,
    h.more₂ (i:=1) (by decide),mul_pos h.ep (pow_pos p.pos 2)]

lemma PR (h : Jump q r d e) :
    area (block A S (R A)) (univ \ S) S ≤ 12*e*q^2 := by
  have hn : 0 ≤ 2*q := by have := p.pos; omega
  have ht := block_bound p.plain (R_nn A) h.ep.le (p.areaSS.trans h.reserve) (univ \ S) S
  have hh := diagonal_bound A (univ \ S) (R A) S S (fun i _ => p.touch_le (univ \ S) i)
  linarith only [ht,hh,column_budget (R A) S S,
    mul_le_mul p.width p.areaSS (area_nn _ _ _) (mul_pos p.rp p.pos).le,
    mul_le_mul_of_nonneg_left p.areaSS hn,h.more₂ (i:=1) (by decide),h.more₂ (i:=0) (by decide),
    mul_le_mul_of_nonneg_left (p.areaR S S) h.ep.le,mul_pos h.ep (pow_pos p.pos 2)]

lemma Pf (h : Jump q r d e) :
    area (fun i j => line A i j * f q A j) (univ \ S) S ≤ 12*e*q^2 := by
  have he (j : X) (_ : j ∈ S) :
      ∑ i ∈ univ \ S, (line A i j * f q A j)^2 ≤ 2*q*(f q A j)^2 := by
    simp only [mul_pow,line,ind_sq,← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change col (line A) (univ \ S) j ≤ _
    rw [col_eq (line_sym p.plain),stripe_line]
    exact p.touch_le _ _
  rw [area_cols]
  have hh := sum_le_sum he
  rw [← mul_sum] at hh
  have hf := (weight_total (fun i => sq_nonneg (f q A i)) S).trans p.energy
  linarith only [hh,mul_le_mul_of_nonneg_left hf p.pos.le,h.more₂ (i:=0) (by decide),
    mul_pos h.ep (pow_pos p.pos 2)]

end Settled

end Full

end
end HMY
