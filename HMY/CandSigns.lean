module

public import HMY.CandWeights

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

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma term_positive :
    ∑ i ∈ club q A S \ coreSet q A S, term q A (trimmed q A S) i ≤
      tile (line A) (club q A S \ coreSet q A S) (trimmed q A S) + 2*q := by
  let C := club q A S
  let Z := coreSet q A S
  let T := trimmed q A S
  have ht (i : X) (hi : i ∈ C \ Z) :
      term q A T i = stripe (line A) T i + 1 := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have h : f q A i = 1 := by
      have hn := (p.club_terms ha).2.2
      change f q A i = 1 - ind Z i at hn
      simpa [ind,hb] using hn
    rw [term,reserve_eq,h,stripe_line]; ring
  have he : (#(C \ Z):ℤ) ≤ 2*q := by
    have hh : (#C:ℤ) ≤ q+3*b₀ := p.club_size
    have := p.bdeep
    have := card_le_card (show C \ Z ⊆ C from sdiff_subset)
    omega
  change ∑ i ∈ C \ Z, term q A T i ≤ tile (line A) (C \ Z) T + 2*q
  rw [sum_congr rfl ht,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← tile]
  omega

lemma core_point (hi : i ∈ coreSet q A S) :
    term q A (trimmed q A S) i ≤ gap q A i - ind (coreSet q A S \ club q A S) i *
      stripe (line A) (trimmed q A S) i +
      ind (major A S \ club q A S) i * stripe (line A) (trimmed q A S) i := by
  have hh : 0 < ind (major A S) i - f q A i := (mem_filter.mp hi).2
  have hn : f q A i ≤ 0 := by have := ind_le (major A S) i; omega
  have ht := p.new_holes.roomy i
  rw [term,stripe_line,gap,abs_of_nonpos hn]
  by_cases hc : i ∈ club q A S
  · have hd := mul_nonpos_of_nonpos_of_nonneg hn ht
    simp only [ind,mem_sdiff,hc,not_true_eq_false,and_false,ite_false,zero_mul]; omega
  by_cases hg : i ∈ major A S
  · have hd := mul_nonpos_of_nonpos_of_nonneg hn ht
    simp only [ind,mem_sdiff,hc,hg,hi,not_false_eq_true,and_self,ite_true,one_mul]; omega
  rw [ind,ite_eq_right hg] at hh
  have he := mul_le_mul_of_nonneg_right (show f q A i ≤ -1 by omega) ht
  simp only [ind,mem_sdiff,hc,hg,hi,not_false_eq_true,and_self,ite_true,false_and,ite_false,one_mul,zero_mul]
  have ho := reserve_eq q A (trimmed q A S) i
  linarith only [he,ho]

lemma term_negative :
    (∑ i ∈ coreSet q A S, term q A (trimmed q A S) i) +
      tile (line A) (coreSet q A S \ club q A S) (trimmed q A S) ≤
        202*q + tile (line A) (major A S \ club q A S) (trimmed q A S) := by
  let Z := coreSet q A S
  let C := club q A S
  let H := major A S
  let T := trimmed q A S
  have he := sum_le_sum (s:=Z) fun i hi => p.core_point hi
  rw [sum_add_distrib,sum_sub_distrib,inc_sum,inc_sum] at he
  have h : Z ∩ (Z \ C) = Z \ C := inter_eq_right.mpr sdiff_subset
  change (∑ i ∈ Z, term q A T i) ≤ (∑ i ∈ Z, gap q A i) -
    tile (line A) (Z ∩ (Z \ C)) T + tile (line A) (Z ∩ (H \ C)) T at he
  rw [h] at he
  have ht := tile_mono (line_nn A)
    (show Z ∩ (H \ C) ⊆ H \ C from inter_subset_right) (Subset.refl T)
  change (∑ i ∈ Z, term q A T i) + tile (line A) (Z \ C) T ≤ 202*q + tile (line A) (H \ C) T
  linarith only [ht,he,(weight_total (gap_nn q A) Z).trans p.gap_total]

end Refined

end Full

end
end HMY
