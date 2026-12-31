module

public import HMY.CandBudgetsSmall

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

lemma colR (J T : Finset X) : ∑ i ∈ J, (col (R A) T i)^2 ≤ 840*d*q^3 := by
  have he (i : X) (_ : i ∈ J) : col (R A) T i ≤ 210*d*q := by
    rw [col_eq (R_sym A)]
    exact (stripe_le (R_nn A) T i).trans (p.t_cap i)
  have h := square_cost _ _ (col_nn (R_nn A) T) he
  rw [col_tile] at h
  linarith only [h,mul_le_mul_of_nonneg_left ((tile_R_le A T J).trans (p.areaR T J))
    (mul_nonneg p.dp.le p.pos.le)]

lemma colU (J T : Finset X) : ∑ i ∈ J, (col (U A) T i)^2 ≤ 45*d*q^3 := by
  have he (i : X) (_ : i ∈ J) : col (U A) T i ≤ 5*d*q := by
    rw [col_eq (U_sym A)]
    exact (stripe_le (U_nn A) T i).trans (p.u_cap i)
  have h := square_cost _ _ (col_nn (U_nn A) T) he
  rw [col_tile,← area_U] at h
  linarith only [h,mul_le_mul_of_nonneg_left (p.areaU T J) (mul_nonneg p.dp.le p.pos.le)]

lemma c_small : ∑ i, (c q A i)^2 ≤ 50000*d*q^2 := by
  simp_rw [sym_degree p.sym]
  have h₁ : 0 ≤ ∑ i, f q A i := le_trans (by norm_num) p.low
  have h₂ : ∑ i, f q A i ≤ 2*q := p.highF
  linarith only [p.norm (f q A),pow_le_pow_left₀ h₁ h₂ 2,
    mul_le_mul_of_nonneg_left p.energy p.pos.le,
    mul_le_mul_of_nonneg_right p.scale.d1 (sq_nonneg q),sq_nonneg q]

lemma excess_sq :
    ∑ i ∈ univ \ S, (stripe (above A) S i)^2 ≤ r*d*q^2 := by
  have h : ∑ i ∈ univ \ S, (stripe (above A) S i)^2 ≤ (#S:ℤ) * wt (tax A) := by
    have hh (i : X) (_ : i ∈ univ \ S) :
        (stripe (above A) S i)^2 ≤ (#S:ℤ)*stripe (tax A) S i :=
      (cs_slice S (above A i)).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun _ _ => above_sq A i _) (Int.natCast_nonneg _))
    have he := sum_le_sum hh
    rw [← mul_sum] at he
    exact he.trans (mul_le_mul_of_nonneg_left (tile_le (tax_nn A) _ _) (Int.natCast_nonneg _))
  have hh : wt (tax A) ≤ d*q := p.tax_low.trans
    (by linarith only [mul_le_mul_of_nonneg_left p.scale.le p.dp.le])
  linarith only [h,mul_le_mul p.width hh (wt_nn (tax_nn A)) (mul_nonneg p.rp.le p.pos.le)]

lemma outside_rows (hi : i ∈ univ \ S) :
    row (U A) i = row (R A) i + c q A i ∧ row (R A) i = stripe (R A) S i := by
  have he : stripe (R A) (univ \ S) i = 0 := sum_eq_zero fun _ hj => p.clean i hi _ hj
  constructor
  · rw [hole_row,p.signed,p.complete hi,mul_zero,zero_add,add_comm]; rfl
  exact (by rw [← stripe_cut (R A) S i,he,zero_add])

end Settled

end Full

end
end HMY
