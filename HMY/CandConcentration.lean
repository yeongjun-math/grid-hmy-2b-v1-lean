module

public import HMY.CandProjection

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

lemma form_estimate (h : Jump q r d e) (j : X) :
    form (U A) (univ \ S) (fun a => R A a j) ≤
      (∑ a ∈ univ \ S, R A a j * block A (univ \ S) (R A) a j) +
      e*∑ a ∈ univ \ S, (R A a j)^2 := by
  let L := univ \ S
  have hb : area (back A (U A)) L L ≤ e^2 := by
    linarith only [p.back_area L,h.slack,mul_pos p.dp p.pos]
  have hv := sliced_rank (back A (U A)) L (fun a => R A a j) h.ep.le hb
  have he (a : X) (_ : a ∈ L) (b : X) (_ : b ∈ L) :
      U A a b * (R A a j * R A b j) ≤
      R A a j * (line A a b * R A b j) + back A (U A) a b * (R A a j * R A b j) := by
    have hm : front A (U A) a b ≤ line A a b :=
      mul_le_of_le_one_right (line_nn A a b) (unit_U A a b)
    rw [back,Pi.sub_apply,Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (R_nn A a j) (R_nn A b j))]
  have ht := sum_le_sum fun a ha => sum_le_sum (he a ha)
  simp only [sum_add_distrib,← mul_sum] at ht
  exact ht.trans (add_le_add_right hv _)

lemma missing_form (h : Jump q r d e) :
    (∑ j ∈ S, form (U A) (univ \ S) (fun a => R A a j)) ≤ 5*e*q^2 := by
  have he := sum_le_sum (s:=S) fun j _ => p.form_estimate h j
  rw [sum_add_distrib,← mul_sum,← area_cols,
    sum_comm (s:=S) (t:=univ \ S) (f:=fun j a => R A a j * block A (univ \ S) (R A) a j),
    ← innerOn] at he
  linarith only [he,p.CT_correlation h,
    mul_le_mul_of_nonneg_left (p.areaR (univ \ S) S) h.ep.le,mul_pos h.ep (pow_pos p.pos 2)]

/-- Almost all the nonconstant energy must arrive at the small block. -/
lemma concentrate (h : Jump q r d e) (h' : Jump q r e a₀) :
    q*tile (R A) (univ \ S) S ≤ area (block A (univ \ S) (R A)) S S + 2*a₀*q^2 := by
  have ht := p.gram_total (R A) S
  rw [← area_cut _ S] at ht
  linarith only [ht,p.missing_form h,p.projected h h',h'.more₂ (i:=0) (by decide),
    mul_le_mul_of_nonneg_left (tile_R_le A (univ \ S) S) p.pos.le,
    mul_pos h'.ep (pow_pos p.pos 2)]

end Settled

end Full

end
end HMY
