module

public import HMY.CandThresholdCost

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

lemma one_col (j : X) :
    ∑ i ∈ univ \ S, (moderate q A i j)^2 ≤ 211*d*q := by
  let L := univ \ S
  have ht (i : X) (_ : i ∈ L) : (moderate q A i j)^2 ≤ R A j i + tax A j i := by
    have hh := pow_le_pow_left₀ (moderate_nn q A i j) (moderate_bounds q A i j).2 2
    rw [tax,flip_R A j i]
    linarith only [hh]
  have he := sum_le_sum ht
  rw [sum_add_distrib,← stripe,← stripe] at he
  have hv := (stripe_le (tax_nn A) L j).trans
    (single_le_sum (f:=row (tax A)) (fun _ _ => nn.row_nn (tax_nn A) _) (mem_univ j))
  change stripe (tax A) L j ≤ wt (tax A) at hv
  change ∑ i ∈ L, (moderate q A i j)^2 ≤ _
  linarith only [he,hv,(stripe_le (R_nn A) L j).trans (p.t_cap j),p.tax_low,
    mul_le_mul_of_nonneg_left p.scale.le p.dp.le]

lemma mod_column (j : X) :
    ∑ i ∈ S, (block A (univ \ S) (moderate q A) i j)^2 ≤ 422*r*d*q^2 := by
  have hh := p.small_col (moderate_nn q A) (univ \ S) j
  linarith only [hh,mul_le_mul_of_nonneg_left (p.one_col j)
    (show 0 ≤ 2*r*q by have := p.rp; have := p.pos; positivity)]

lemma mod_point (hi : i ∈ S) (hj : j ∈ S) :
    block A (univ \ S) (moderate q A) i j ≤ bridge A S i j + touch A S j :=
  (block_mono A _ i j (fun l _ => (moderate_bounds q A l j).2)).trans
    (bridge_compare p.plain p.clean hi hj)

lemma mod_energy (h : Jump q r d e) (h' : Jump q r e a₀) :
    area (block A (univ \ S) (moderate q A)) S S ≤
      area (bridge A S) S S + 1641*r*a₀*q^2 := by
  have hh := threshold_area (u:=touch A S) h'.ep
    (block_nn A (univ \ S) (moderate_nn q A))
    (fun _ hj _ hi => p.mod_point hi hj) (fun j _ => p.mod_column j)
  have ht := (weight_total (fun j => sq_nonneg (touch A S j)) S).trans p.b_sq
  have hv := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 422*r*d*q^2 by have := p.rp; have := p.dp; positivity)
  apply (mul_le_mul_iff_right₀ (pow_pos h'.ep 2)).mp
  linarith only [hh,hv,mul_le_mul_of_nonneg_left p.moderate_mass (pow_pos h'.ep 3).le,
    mul_le_mul_of_nonneg_right (jump_cube h h') (sq_nonneg q),
    mul_le_mul_of_nonneg_right p.scale.r1 (mul_nonneg (pow_pos h'.ep 3).le (sq_nonneg q))]

lemma bridge_energy (h : Jump q r d e) (h' : Jump q r e a₀) :
    q*tile (R A) (univ \ S) S ≤ area (bridge A S) S S + 1650*r*a₀*q^2 := by
  linarith only [p.concentrate h h',p.rej_loss h,p.mod_energy h h',
    mul_le_mul_of_nonneg_right h'.strict (sq_nonneg q),
    mul_le_mul_of_nonneg_right p.scale.r1 (mul_nonneg h'.ep.le (sq_nonneg q)),
    mul_pos h'.ep (pow_pos p.pos 2)]

end Settled

end Full

end
end HMY
