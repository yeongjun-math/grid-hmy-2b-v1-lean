module

public import HMY.CandOutlay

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

namespace Framed
variable (p : Framed q A S J)
include p

lemma small_inside :
    tile (R A) J J ≤ 102*q*(#J:ℤ)^2 := by
  have ht (i : X) (_ : i ∈ J) (j : X) (_ : j ∈ J) : R A i j ≤ 102*q := by
    have h : (#(A i ∩ A j):ℤ) ≤ 102*q :=
      (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.deg_bound i)
    unfold R; split <;> have := p.pos <;> omega
  have hh := isum_hi fun i hi => isum_hi (ht i hi)
  unfold tile stripe
  linarith only [hh]

lemma many_repeat (i : X) : q*negW q A i ≤ errors A i + 202*q := by
  have h := (abs_le.mp (p.c_bound i)).2
  have hq := p.pos
  unfold negW
  rcases max_choice (-f q A i) 0 with h'|h' <;> rw [h']
  · linarith only [h,p.signed i,Int.natCast_nonneg (#(miss A i))]
  linarith only [hq,er_nn A i]

lemma head_charge :
    (q+1)*(∑ i ∈ J, negW q A i) ≤ tile (R A) J (univ \ J) +
      102*q*(#J:ℤ)^2 + 202*q*(#J:ℤ) + 100*q := by
  have he := sum_le_sum (s:=J) fun i _ => p.many_repeat i
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  have ht := tile_split (R A) J J
  change _ = ∑ i ∈ J, errors A i at ht
  linarith only [he,ht,p.small_inside,(weight_total (neg_nn q A) J).trans p.neg_max]

lemma collect :
    2*tile (tax A) S (univ \ S) + remCost A S J + 4*blast A S + 4*posSq q A ≤
      4*debt q A S J + 4*tile (line A) S S + 4*(#S:ℤ) +
      500*q*(#J:ℤ)^2 + 1000*q*(#J:ℤ) + 500*q := by
  have he := p.outlay
  rw [p.shield.split p.plain,turn_cost] at he
  linarith only [he,p.head_charge,p.pos_price J p.incl,tile_nn (tax_nn A) J (univ \ J),
    mul_nonneg p.pos.le (sq_nonneg (#J:ℤ)),mul_nonneg p.pos.le (Int.natCast_nonneg #J),p.pos]

lemma due (hr : Window q r d) (hs : (#S:ℤ) ≤ r*q) (hj : (#J:ℤ) ≤ r) :
    wt (tax A) + remCost A S J + blast A S + posSq q A ≤
      12*debt q A S J + d*q := by
  have ht := wt_partition (tax_sym A) S
  rw [p.clean.tax0] at ht
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Int.natCast_nonneg _) hj 2) p.pos.le
  have hf := mul_le_mul_of_nonneg_left hj p.pos.le
  have h₁ := mul_le_mul_of_nonneg_right hr.room₂ p.pos.le
  have h₂ := mul_le_mul_of_nonneg_right hr.room₁ p.pos.le
  have h₃ := mul_le_mul_of_nonneg_right (hr.room (i:=0) (by decide)) p.pos.le
  linarith only [ht,p.collect,tax_charge A J S,tile_nn (tax_nn A) S (univ \ S),
    posSq_nn q A,blast_nn A S,hs,p.internal hr hs,he,hf,h₁,h₂,h₃,p.pos]

end Framed

end Full

end
end HMY
