module

public import HMY.CandSwitch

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

def uniqueOn (A : Board X X) (L : Finset X) : Prop := ∀ i ∈ L, ∀ j ∈ L, R A i j = 0
def seals (A : Board X X) (S J : Finset X) := ∀ i ∈ J, A i ⊆ S
def remCost (A : Board X X) (S J : Finset X) :=
  tile (turns A (univ \ J)) S S + tile (turns A J) S S
def blast (A : Board X X) (S : Finset X) := ∑ i ∈ univ \ S, max (row (U A) i - 1) 0
def debt (q : ℤ) (A : Board X X) (S J : Finset X) :=
  ∑ i ∈ S \ J, negW q A i * reserve q A S i
def posSq (q : ℤ) (A : Board X X) := ∑ i, (posW q A i)^2

lemma blast_nn (A : Board X X) (S : Finset X) : 0 ≤ blast A S :=
  sum_nonneg fun _ _ => le_max_right _ _
lemma rem_nn (A : Board X X) (S J : Finset X) : 0 ≤ remCost A S J :=
  add_nonneg (tile_nn (turns_nn _ _) _ _) (tile_nn (turns_nn _ _) _ _)
lemma posSq_nn (q : ℤ) (A : Board X X) : 0 ≤ posSq q A :=
  sum_nonneg fun _ _ => sq_nonneg _
lemma uniqueOn.zero (h : uniqueOn A L) : tile (R A) L L = 0 :=
  sum_eq_zero fun i hi => sum_eq_zero fun j hj => h i hi j hj
lemma uniqueOn.slim (h : uniqueOn A L) : Slim (R A) L := by
  intro i hi; rw [sum_eq_zero fun j hj => h i hi j hj]
  norm_num
lemma uniqueOn.tax0 (h : uniqueOn A L) : tile (tax A) L L = 0 := by
  apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj
  simp [tax,h i hi j hj]
lemma uniqueOn.restrict (h : uniqueOn A L) (hT : T ⊆ L) : uniqueOn A T :=
  fun i hi j hj => h i (hT hi) j (hT hj)
lemma uniqueOn.meet (g : Plain A) (h : uniqueOn A L) (i j : X) : meetOff A L i j ≤ 1 := by
  have he := turns_switch g univ L
  rw [turn_cost,h.zero,h.tax0] at he
  have hh : turns A L i j ≤ tile (turns A L) univ univ :=
    (stripe_single (turns_nn A L) (mem_univ j) i).trans
      (single_le_sum (f:=stripe (turns A L) univ) (fun _ _ => stripe_nn (turns_nn A L) _ _) (mem_univ i))
  rw [he] at hh
  unfold turns pairs at hh
  by_contra! hn'
  have hp := mul_pos (show 0 < meetOff A L i j by omega) (show 0 < meetOff A L i j - 1 by omega)
  omega
lemma seals.keep (h : seals A S J) (hi : i ∈ J) (j : X) :
    turns A S i j = turns A univ i j := by
  have hs : A i ∩ A j ⊆ S := inter_subset_left.trans (h i hi)
  simp [turns,meetOff,meetOn,inter_eq_left.mpr hs]
lemma split_turns (A : Board X X) (J : Finset X) (i j : X) :
    turns A univ i j = turns A (univ \ J) i j + turns A J i j +
      2*through A J (univ \ J) i j := by
  unfold turns pairs through
  rw [← meetOff_cut A J]; ring
lemma seals.split (g : Plain A) (h : seals A S J) :
    tile (turns A univ) S S =
      remCost A S J + 2*tile (turns A univ) J (univ \ J) := by
  have he : tile (through A J (univ \ J)) S S = tile (turns A univ) J (univ \ J) := by
    rw [through_switch g S (disjoint_sdiff_self_right)]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => h.keep hi j
  rw [← he,remCost]
  unfold tile stripe
  have hx := sum_congr (s₁:=S) rfl fun i _ =>
    sum_congr (s₁:=S) rfl fun j _ => split_turns A J i j
  simp only [sum_add_distrib,← mul_sum] at hx
  exact hx


lemma tax_point (A : Board X X) (J : Finset X) (i j : X) :
    tax A i j ≤ 2*(turns A (univ \ J) i j + turns A J i j) := by
  have hh := meetOff_cut A J i j
  have hu := meetOff_nn A univ i j
  rw [tax,repeat_off]
  by_cases h : 2 ≤ meetOff A univ i j
  · rw [max_eq_left (by omega : 0 ≤ meetOff A univ i j - 1)]
    unfold turns pairs
    rw [← hh]
    linarith only [sq_nonneg (meetOff A (univ \ J) i j - meetOff A J i j),hh,h]
  have h₀ : max (meetOff A univ i j - 1) 0 = 0 := by omega
  rw [h₀]; have := turns_nn A (univ \ J) i j; have := turns_nn A J i j
  omega
lemma tax_charge (A : Board X X) (J S : Finset X) : tile (tax A) S S ≤ 2*remCost A S J := by
  have hh := sum_le_sum (s:=S) fun i _ => sum_le_sum (s:=S) fun j _ => tax_point A J i j
  simp only [sum_add_distrib,← mul_sum] at hh
  exact hh
lemma rem_point (A : Board X X) (J : Finset X) (i j : X) :
    R A i j ≤ turns A (univ \ J) i j + meetOn A J i j := by
  have hh := meetOff_cut A J i j
  have he := meetOn_nn A J i j
  have hl : meetOff A J i j ≤ meetOn A J i j := by unfold meetOff; split <;> omega
  have ht : meetOff A (univ \ J) i j - 1 ≤ turns A (univ \ J) i j := by
    unfold turns pairs; linarith only [sq_nonneg (meetOff A (univ \ J) i j - 1)]
  rw [repeat_off]
  have := turns_nn A (univ \ J) i j
  omega
lemma rem_mixed (g : Plain A) (J : Finset X) (h₁ : T ⊆ S) (h₂ : L ⊆ S) :
    tile (R A) T L ≤ remCost A S J + ∑ i ∈ J, touch A T i * touch A L i := by
  have hh := sum_le_sum (s:=T) fun i _ => sum_le_sum (s:=L) fun j _ => rem_point A J i j
  simp only [sum_add_distrib] at hh
  change tile (R A) T L ≤ tile (turns A (univ \ J)) T L + tile (meetOn A J) T L at hh
  rw [meetOn_identity g] at hh
  exact hh.trans (add_le_add_left ((tile_mono (turns_nn _ _) h₁ h₂).trans
    (le_add_of_nonneg_right (tile_nn (turns_nn _ _) _ _))) _)

end Full

end
end HMY
