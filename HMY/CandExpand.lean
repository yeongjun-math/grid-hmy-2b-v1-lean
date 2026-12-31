module

public import HMY.CandAccumulate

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

namespace Protected
variable (p : Protected q A S)
include p

lemma debt_transfer (h : 0 ≤ d) (hj : (#J:ℤ) ≤ r) (hc : ∀ i j : X, i ≠ j → (#(A i ∩ A j):ℤ) ≤ d) :
    debt q A (hold A S J) J ≤ debt q A S J + 100*q*r*d := by
  have hr : 0 ≤ r := (Int.natCast_nonneg _).trans hj
  have he (i : X) (hi : i ∉ J) : touch A (hold A S J) i ≤ touch A S i + r*d := by
    have hs : A i ∩ hold A S J ⊆ (A i ∩ S) ∪ J.biUnion (fun y => A i ∩ A y) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      rcases mem_union.mp hb with hh|hh
      · exact mem_union_left _ (mem_inter.mpr ⟨ha,hh⟩)
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hh
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨ha,hxy⟩⟩)
    have ht : touch A (hold A S J) i ≤ touch A S i + (#(J.biUnion fun y => A i ∩ A y):ℤ) := by
      unfold touch; exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    have hh : (#(J.biUnion fun y => A i ∩ A y):ℤ) ≤ ∑ y ∈ J, (#(A i ∩ A y):ℤ) := by
      exact_mod_cast (card_biUnion_le (s:=J) (t:=fun y => A i ∩ A y))
    have hk := isum_hi (s:=J) fun y hy => hc i y (fun e => hi (e.symm ▸ hy))
    exact ht.trans (add_le_add_right (hh.trans (hk.trans (mul_le_mul_of_nonneg_right hj h))) _)
  let T := hold A S J \ J
  have ht (i : X) (hi : i ∈ T) :
      negW q A i * reserve q A (hold A S J) i ≤
        negW q A i * reserve q A S i + negW q A i * (r*d) := by
    rw [reserve_eq,reserve_eq]
    linarith only [mul_le_mul_of_nonneg_left (he i (mem_sdiff.mp hi).2) (neg_nn q A i)]
  have ho : (∑ i ∈ T, negW q A i * reserve q A S i) = debt q A S J := by
    symm
    apply sum_subset (sdiff_subset_sdiff subset_union_left (Subset.refl J))
    intro i hi hn
    have hf := p.complete (i:=i) (mem_sdiff.mpr ⟨mem_univ _,fun h' =>
      hn (mem_sdiff.mpr ⟨h',(mem_sdiff.mp hi).2⟩)⟩)
    simp [negW,hf]
  have hh := sum_le_sum ht
  rw [sum_add_distrib,ho,← sum_mul] at hh
  change (∑ i ∈ T, negW q A i * reserve q A (hold A S J) i) ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right ((weight_total (neg_nn q A) T).trans p.neg_max)
    (mul_nonneg hr h)]

end Protected

end Full

end
end HMY
