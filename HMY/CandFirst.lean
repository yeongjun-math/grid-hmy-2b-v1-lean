module

public import HMY.CandSurplus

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

namespace SparseHoles
variable (p : SparseHoles q r d A S)
include p

lemma mid :
    2*q^2 + q*deficit q A - 6*d*q ≤ 2*tile (U A) (univ \ S) S := by
  linarith only [p.balance_out,p.busy,p.charge,p.against,p.link_lb,p.low]

lemma first :
    tile (U A) S S + (∑ i, (f q A i)^2) + q*deficit q A + wt (tax A) ≤ 20*d*q := by
  have h : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega)
  linarith only [h,ht,p.mid,p.hole_budget,p.holes_part,p.dq,p.pos,tile_nn (U_nn A) S S,
    mul_pos p.dp p.pos]

lemma first_terms :
    tile (U A) S S ≤ 20*d*q ∧ (∑ i, (f q A i)^2) ≤ 20*d*q ∧
      deficit q A ≤ 20*d ∧ wt (tax A) ≤ 20*d*q := by
  have h : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega)
  have h₁ := p.first
  have h₂ := tile_nn (U_nn A) S S
  have h₃ := wt_nn (tax_nn A)
  refine ⟨by omega,by omega,?_,by omega⟩
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [h,h₁,h₂,h₃]

lemma lead :
    q^2-3*d*q ≤ tile (U A) (univ \ S) S := by
  linarith only [p.mid,mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega)]

lemma inner_R :
    2*q^2-100*d*q ≤ wt (R A) := by
  have hu : wt (U A) + (∑ i, (f q A i)^2) =
        (2*q+1)*deficit q A + wt (R A) := by
    unfold wt
    simp_rw [hole_row]
    exact p.exact_budget
  have h : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hu,p.holes_part,tile_nn (U_nn A) S S,p.lead,h,p.first_terms.2.2.1,
    mul_le_mul_of_nonneg_left p.first_terms.2.2.1 p.pos.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ q by have := p.pos; omega) p.dp.le,
    mul_pos p.dp p.pos]

lemma c_light :
    ∑ i, (c q A i)^2 ≤ 100*d*q^2 := by
  simp_rw [sym_degree p.sym]
  have he := p.norm (f q A)
  rw [← deficit] at he
  have ht : (deficit q A)^2 ≤ 4*q^2 := by
    have hm : 0 ≤ deficit q A := by have := p.low; omega
    have hq := p.pos
    nlinarith only [hm,p.highF,hq]
  linarith only [he,ht,mul_le_mul_of_nonneg_left p.first_terms.2.1 p.pos.le,
    mul_le_mul_of_nonneg_right p.scale.d1 (sq_nonneg q),sq_nonneg q]

lemma c_on (j : Jump q r d e) : ∑ i ∈ S, |c q A i| ≤ e*q := by
  have he := cs_on S (fun i => |c q A i|)
  simp_rw [sq_abs] at he
  have hh := he.trans (mul_le_mul p.width p.c_light
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg p.rp.le p.pos.le))
  apply cs_root (mul_nonneg j.ep.le p.pos.le)
  linarith only [hh,mul_le_mul_of_nonneg_right (j.space (i:=1) (by decide)) (sq_nonneg q),
    show 0 ≤ r*d*q^3 by have := p.rp; have := p.pos; have := p.dp; positivity]

lemma surplus_bound (j : Jump q r d e) : surplus q A S ≤ e*q := by
  have h := sum_mul_sq_le_sq_mul_sq S (f q A) (reserve q A S)
  have h₁ := (weight_total (fun i => sq_nonneg (f q A i)) S).trans p.first_terms.2.1
  have h₂ := (weight_total (fun i => sq_nonneg (reserve q A S i)) S).trans
    (p.reserve_norm S p.largeR p.width)
  have he := h.trans (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    (by have := p.dp; have := p.pos; positivity))
  apply cs_root (mul_nonneg j.ep.le p.pos.le)
  unfold surplus term
  linarith only [he,mul_le_mul_of_nonneg_right (j.space (i:=2) (by decide)) (sq_nonneg q),
    show 0 ≤ r^2*d*q^3 by have := p.pos; have := p.dp; positivity]

lemma crossing (j : Jump q r d e) : tile (R A) (univ \ S) S ≤ 2*e*q := by
  linarith only [p.balance_out,p.link_lb,p.missing_upper,p.surplus_bound j,p.low,p.dq,p.pos,
    mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega),
    mul_le_mul_of_nonneg_right j.small p.pos.le]

lemma rare_holes (j : Jump q r d e) : tile (back A (U A)) (univ \ S) S ≤ 3*e*q := by
  linarith only [p.busy,p.charge,p.crossing j,p.missing_upper,p.dq,p.pos,
    mul_le_mul_of_nonneg_right j.small p.pos.le]

lemma core (j : Jump q r d e) : q^2-5*e*q ≤ tile (R A) S S := by
  have hu : (#(univ \ S):ℤ) ≤ Fintype.card X := Int.ofNat_le.mpr (card_le_univ _)
  linarith only [p.r_part,p.inner_R,p.inner_bound,p.order,p.crossing j,p.dq,p.pos,
    hu,mul_le_mul_of_nonneg_right j.small p.pos.le]

end SparseHoles

end Full

end
end HMY
