module

public import HMY.CandApart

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

lemma triple_upper : mass3 A (A x) ≤ 50000*d*q^2 := by
  have hh : tile (markErr q d A x) (A x) (A x) =
      2*(#(A x):ℤ)*(∑ i ∈ A x, edgeErr q d A x i) +
      (∑ i ∈ A x, gap q A i)^2 + 2*mixed A x + tile (peripheral q A x) (A x) (A x) := by
    rw [← tile_mixCost]
    simp only [tile,stripe,markErr,sum_add_distrib,sum_const,nsmul_eq_mul,
      ← mul_sum,← sum_mul,sum_comm (s:=A x) (t:=A x) (f:=fun i j => mixCost A x j i)]
    ring
  have he := (weight_total (gap_nn q A) (A x)).trans p.gap_total
  have h₀ : 0 ≤ ∑ i ∈ A x, gap q A i := sum_nonneg fun _ _ => gap_nn _ _ _
  linarith only [p.three_charge,hh,mul_le_mul_of_nonneg_left p.small_edge (Int.natCast_nonneg #(A x)),
    mul_le_mul_of_nonneg_right p.deg_short (mul_nonneg p.dn.le p.pos.le),
    pow_le_pow_left₀ h₀ he 2,p.mix,p.outer_price,mul_le_mul_of_nonneg_right p.dp (sq_nonneg q),
    sq_nonneg q]

lemma triple_weight :
    ∑ v ∈ A x, tile (R A) (remain A (A x) v) (remain A (A x) v) ≤ 51000*d*q^2 := by
  have h := sum_le_sum (s:=A x) fun v _ => (bit_tile A (remain A (A x) v)).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  change _ ≤ (∑ v ∈ A x, shade A (A x) v) + _ at h
  rw [missing_mass] at h
  linarith only [h,p.triple_upper,mul_le_mul p.deg_short p.cost (wt_nn (tax_nn A)) (by have := p.pos; omega),
    mul_nonneg p.dn.le (sq_nonneg q)]

lemma second_lb :
    2*q*negW q A x*(q+negW q A x) - 51000*d*q^2 ≤
      2*∑ v ∈ A x, (linkDegree A (A x) v)^2 := by
  have he := mul_le_mul_of_nonneg_left p.links_lower (Int.natCast_nonneg #(A x))
  have ht := mul_le_mul_of_nonneg_right p.deg_short (mul_nonneg p.dn.le p.pos.le)
  have h : (#(A x):ℤ)*(2*q*negW q A x) ≥
      2*q*negW q A x*(q+negW q A x) := by
    rw [p.deg_x]
    linarith only [mul_nonneg p.pos.le (neg_nn q A x)]
  linarith only [he,ht,h,mass_degree A (A x),p.triple_upper,mul_nonneg p.dn.le (sq_nonneg q)]

end Localized

end Full

end
end HMY
