module

public import HMY.CandRectNorm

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

lemma rej_row (hi : i ∈ univ \ S) :
    ∑ j ∈ S, (rejected q A i j)^2 ≤ stripe (tax A) S i + 2*max (row (U A) i-1) 0 := by
  by_cases h : row (R A) i ≤ 2*(1+|c q A i|)
  · simp only [rejected,Pi.sub_apply,moderate,ite_eq_left h,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    exact add_nonneg (stripe_nn (tax_nn A) _ _) (mul_nonneg (by decide) (le_max_right _ _))
  simp only [rejected,Pi.sub_apply,moderate,ite_eq_right h,sub_zero,stripe,tax,sum_sub_distrib]
  have ht := (p.outside_rows hi).1
  have he : (∑ j ∈ S, R A i j) ≤ row (R A) i := stripe_le (R_nn A) S i
  have := neg_le_abs (c q A i)
  omega

lemma rej_area : area (rejected q A) (univ \ S) S ≤ 3*d*q := by
  have hh := sum_le_sum fun _ hi => p.rej_row hi
  rw [sum_add_distrib,← mul_sum] at hh
  change area _ _ _ ≤ tile (tax A) (univ \ S) S + 2*blast A S at hh
  linarith only [hh,(tile_le (tax_nn A) (univ \ S) S).trans p.tax_low,
    p.shock,mul_le_mul_of_nonneg_right p.scale.le p.dp.le]

lemma rej_bound : area (block A (univ \ S) (rejected q A)) S S ≤ 6*r*d*q^2 := by
  have hh := p.small_output (rejected_nn q A) (univ \ S) S
  linarith only [hh,mul_le_mul_of_nonneg_left p.rej_area
    (show 0 ≤ 2*r*q by have := p.rp; have := p.pos; positivity)]

lemma raw_bound : area (block A (univ \ S) (R A)) S S ≤ 8*r*q^3 := by
  have hh := p.small_output (R_nn A) (univ \ S) S
  linarith only [hh,mul_le_mul_of_nonneg_left (p.areaR (univ \ S) S)
    (show 0 ≤ 2*r*q by have := p.rp; have := p.pos; positivity)]

lemma rej_loss (h : Jump q r d e) :
    area (block A (univ \ S) (R A)) S S ≤
      area (block A (univ \ S) (moderate q A)) S S + e*q^2 := by
  let T := block A (univ \ S) (R A)
  let V := block A (univ \ S) (moderate q A)
  have hl : area (T-V) S S ≤ 6*r*d*q^2 := by
    have := p.rej_bound
    rw [rejected,block_sub] at this; exact this
  have hx : 100*innerOn T (T-V) S S ≤ e*q^2 := by
    apply h.product_cap₂ (i:=3) (by decide)
    apply (innerOn_cs _ _ _ _).trans
    have hh := mul_le_mul (show area T S S ≤ 8*r*q^3 from p.raw_bound) hl (area_nn _ _ _)
      (show 0 ≤ 8*r*q^3 by have := p.rp; have := p.pos; positivity)
    have hp : 0 < r^2*d*q^5 := by have := p.rp; have := p.dp; have := p.pos; positivity
    linarith only [hh,mul_le_mul_of_nonneg_right p.big hp.le,hp]
  have ht (i j : X) : (T i j)^2 ≤ (V i j)^2 + 2*(T i j * (T-V) i j) := by
    simp only [Pi.sub_apply]
    linarith only [sq_nonneg (T i j - V i j)]
  have hh := sum_le_sum (s:=S) fun i _ => sum_le_sum (s:=S) fun j _ => ht i j
  simp only [sum_add_distrib,← mul_sum] at hh
  change area T S S ≤ area V S S + _
  change area T S S ≤ area V S S + 2*innerOn T (T-V) S S at hh
  linarith only [hh,hx,mul_pos h.ep (pow_pos p.pos 2)]

end Settled

end Full

end
end HMY
