module

public import HMY.CandRowSecond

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


namespace Localized
variable (p : Localized q d A x)
include p

lemma dn : 0 < d := p.dp
lemma dsmall : d ≤ q := by have := p.bulk; have := p.dp; omega
lemma dsq : d^2 ≤ d*q := by linarith only [mul_le_mul_of_nonneg_left p.dsmall p.dn.le]
lemma dq : q ≤ d*q := le_mul_of_one_le_left p.pos.le p.dp
lemma cost : wt (tax A) ≤ d*q := p.tax_low.trans p.dsq
lemma single_tax (i : X) : row (tax A) i ≤ d*q :=
  (single_le_sum (f:=row (tax A)) (fun _ _ => nn.row_nn (tax_nn A) _) (mem_univ i)).trans p.cost
lemma deg_x : (#(A x):ℤ) = q+1 + negW q A x := by
  rw [deg_f q A x,negW]; have := p.high; omega
lemma deg_short : (#(A x):ℤ) ≤ 2*q := by
  have := p.deg_x; have := p.excess_degree x; have := p.large; omega

lemma few_excess :
    (∑ i ∈ A x, max (linkDegree A (A x) i - q) 0) ≤ 110*d*q := by
  have hs := sum_le_sum (s:=A x) fun i hi => p.level_cap hi
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  linarith only [hs,p.extra_load x,p.single_tax x,p.deg_short,p.dq,p.pos,
    (weight_total (neg_nn q A) (A x)).trans p.neg_max]

lemma box_upper : tile (R A) (A x) (A x) ≤ 2*q*negW q A x + 410*d*q := by
  have he := p.signed x
  rw [p.box_price,negW,max_eq_left (by have := p.high; omega : 0 ≤ -f q A x)]
  have h := p.rare
  rw [hole_row] at h
  linarith only [p.single_tax x,he,h,(abs_le.mp (p.c_bound x)).1,p.dq,p.pos]

lemma links_lower : 2*q*negW q A x - 410*d*q ≤ tile (bit A) (A x) (A x) := by
  have he := p.signed x
  have hv := (bit_tile A (A x)).2
  rw [p.box_price] at hv
  rw [negW,max_eq_left (by have := p.high; omega : 0 ≤ -f q A x)]
  linarith only [p.cost,he,hv,(abs_le.mp (p.c_bound x)).2,p.dq,p.pos,
    Int.natCast_nonneg (#(miss A x)),nn.row_nn (tax_nn A) x]

lemma links_upper : tile (bit A) (A x) (A x) ≤ 2*q*negW q A x + 410*d*q :=
  (bit_tile A (A x)).1.trans p.box_upper

lemma norm_above :
    ∑ i, (above A x i)^2 ≤ d^2 :=
  (sum_le_sum (s:=univ) (fun i _ => above_sq A x i)).trans
    ((single_le_sum (f:=row (tax A)) (fun _ _ => nn.row_nn (tax_nn A) _) (mem_univ x)).trans p.tax_low)

end Localized

end Full

end
end HMY
