module

public import HMY.CandIntegrate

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

namespace Holes
variable (p : Holes q A S)
include p

lemma heavy_term (i : X) :
    (q+1)*term q A S i ≤ reserve q A S i * stripe (U A) (univ \ S) i +
      reserve q A S i * stripe (U A) S i + 204*q*reserve q A S i := by
  have he := stripe_cut (U A) S i
  rw [hole_row,p.signed] at he
  have hh : (q+1)*f q A i ≤ stripe (U A) (univ \ S) i + stripe (U A) S i + 204*q := by
    have hf : f q A i ≤ q+1 := by unfold f; omega
    linarith only [he,hf,er_nn A i,neg_le_abs (c q A i),p.c_bound i,p.pos]
  unfold term
  linarith only [mul_le_mul_of_nonneg_right hh (p.roomy i)]

lemma weighted_term (hs : (#S:ℤ) ≤ 3*q) (hj : J ⊆ S) (ht : T ⊆ S \ J)
    (hn : Root q n) (hm : 0 ≤ e) (he : e ≤ q+1) (hf : ∀ i ∈ J, reserve q A S i ≤ e) :
    2*(∑ i ∈ J, term q A S i) ≤
      2*tile (R A) (univ \ S) S + 2*(#(alone A S):ℤ) + tile (U A) S S - tile (U A) T T +
      2*e*n + 20*q + 500*∑ i ∈ J, reserve q A S i := by
  have hh := sum_le_sum (s:=J) fun i _ => p.heavy_term i
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  have hs' := p.weighted_inside hs hj ht
  have h₁ := p.weighted hj hn hm hf
  have hq := p.pos
  have hl : 0 ≤ ∑ i ∈ J, reserve q A S i := sum_nonneg fun _ _ => p.roomy _
  have hr := tile_nn (R_nn A) (univ \ S) S
  have hi := Int.natCast_nonneg (#(alone A S))
  have hp := hn.pos
  apply (mul_le_mul_iff_right₀ (show 0 < q+1 by omega)).mp
  linarith only [hh,hs',h₁,mul_le_mul_of_nonneg_left hs hm,
    mul_le_mul_of_nonneg_right he hq.le,mul_le_mul_of_nonneg_right he hr,
    mul_le_mul_of_nonneg_right he hi,mul_nonneg hm (show 0 ≤ n by omega),
    hq,sq_nonneg q,hl,mul_nonneg hq.le hl]

lemma offset (hs : (#S:ℤ) ≤ 3*q) (hj : J ⊆ S) (ht : T ⊆ S \ J)
    (hn : Root q n) (hm : 0 ≤ e) (he : e ≤ q+1) (hf : ∀ i ∈ J, reserve q A S i ≤ e) :
    tile (U A) T T ≤
      2*(∑ i ∈ S \ J, term q A S i) + 4*(#(alone A S):ℤ) +
      2*e*n + 34*q + 500*∑ i ∈ J, reserve q A S i := by
  have h : (∑ i ∈ S \ J, term q A S i) + (∑ i ∈ J, term q A S i) =
      surplus q A S := sum_sdiff hj
  linarith only [p.bottom,p.weighted_term hs hj ht hn hm he hf,h,hs]

end Holes

end Full

end
end HMY
