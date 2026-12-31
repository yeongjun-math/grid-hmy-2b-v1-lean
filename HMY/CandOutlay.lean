module

public import HMY.CandNarrow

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

structure Protected (q : ℤ) (A : Board X X) (S : Finset X) : Prop extends Cut q A S where
  clean : uniqueOn A (univ \ S)

structure Framed (q : ℤ) (A : Board X X) (S J : Finset X) : Prop extends Protected q A S where
  incl : J ⊆ S
  shield : seals A S J

lemma firm (p : Candidate q A) (hs : defects q A ⊆ S) (h : uniqueOn A (univ \ S)) :
    Protected q A S := ⟨⟨p,hs,h.slim⟩,h⟩

lemma Protected.widen (p : Protected q A S) (hs : S ⊆ T) : Protected q A T :=
  firm p.toCandidate (p.reg.trans hs)
    (p.clean.restrict (sdiff_subset_sdiff (Subset.refl _) hs))

lemma all_R_part (h : uniqueOn A (univ \ S)) :
    tile (R A) (univ \ S) univ = tile (R A) S (univ \ S) := by
  rw [tile_flip (R_sym A) _ univ,← tile_cut (R A) S (univ \ S),h.zero,zero_add]

lemma cover_tax (g : Plain A) (h : uniqueOn A (univ \ S)) :
    4*tile (R A) (univ \ S) univ + 2*tile (tax A) S (univ \ S) +
      tile (turns A univ) S S = (#(squares A):ℤ) := by
  rw [← turn_total g,wt_partition (turns_sym A univ) S,
    turn_cost A (univ \ S),h.zero,h.tax0,turn_cost A S (univ \ S),all_R_part h]
  ring

namespace Protected
variable (p : Protected q A S)
include p

lemma outlay :
    2*tile (tax A) S (univ \ S) + tile (turns A univ) S S +
      4*blast A S + 4*surplus q A S ≤
      4*tile (line A) S S + 4*(#S:ℤ) + 12*q := by
  have hb := (outside_blast p.plain p.even p.reg p.clean).1
  linarith only [hb,p.aggregate,cover_tax p.plain p.clean,p.cycles,p.order,size_cut S,p.highF,p.pos]

lemma pos_price (J : Finset X) (ht : J ⊆ S) :
    posSq q A ≤ surplus q A S + debt q A S J + (q+1)*∑ i ∈ J, negW q A i := by
  have he (i : X) : (posW q A i)^2 ≤ term q A S i + negW q A i * reserve q A S i := by
    have hr := reserve_eq q A S i
    have hs := touch_nn A S i
    unfold posW negW term
    by_cases h : f q A i ≤ 0
    · rw [max_eq_right h,max_eq_left (by omega)]; linarith only
    rw [max_eq_left (by omega),max_eq_right (by omega)]
    linarith only [mul_le_mul_of_nonneg_left (show f q A i ≤ reserve q A S i by omega)
      (show 0 ≤ f q A i by omega)]
  have ht₀ : ∑ i ∈ S, (posW q A i)^2 = posSq q A := by
    apply tile_ss; intro i hi
    simp [posW,p.complete (mem_sdiff.mpr ⟨mem_univ _,hi⟩)]
  have hh := sum_le_sum (s:=S) fun i _ => he i
  rw [sum_add_distrib,ht₀,← sum_sdiff (f:=fun i => negW q A i * reserve q A S i) ht] at hh
  have h := sum_le_sum (s:=J) fun i _ =>
    mul_le_mul_of_nonneg_left (reserve_le q A S i) (neg_nn q A i)
  rw [← sum_mul] at h
  unfold debt surplus
  linarith only [hh,h]

lemma internal (hr : Window q r d) (hs : (#S:ℤ) ≤ r*q) :
    100*tile (line A) S S ≤ d*q := by
  apply hr.cost_le (i:=4) (by decide)
  have hh := p.between S S
  simp_rw [tile,stripe_line,touch]
  have hk : (#S:ℤ)^2 + 4*q*(#S:ℤ) ≤ 2*r^2*q^2 := by
    linarith only [pow_le_pow_left₀ (Int.natCast_nonneg _) hs 2,
      mul_le_mul_of_nonneg_left hs p.pos.le,
      mul_le_mul_of_nonneg_right (show 4*r ≤ r^2 by nlinarith [hr.large]) (sq_nonneg q)]
  have hu := mul_le_mul hs hk (show 0 ≤ (#S:ℤ)^2+4*q*(#S:ℤ) by have := p.pos; positivity)
    (mul_nonneg hr.rp.le p.pos.le)
  linarith only [hh,hu,sq_nonneg (∑ i ∈ S, (#(A i ∩ S):ℤ)),mul_le_mul_of_nonneg_right hr.large (show 0 ≤ r^3*q^3 by have := hr.rp; have := p.pos; positivity)]

end Protected

end Full

end
end HMY
