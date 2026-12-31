module

public import HMY.CoverObstruction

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

/-- Restricted numbers of common neighbors, zeroed on the diagonal in meetOff. -/
def meetOn (A : Board X X) (S : Finset X) : Wt X :=
  fun i j => (#((A i ∩ A j) ∩ S):ℤ)
def meetOff (A : Board X X) (S : Finset X) : Wt X :=
  fun i j => if i=j then 0 else meetOn A S i j
def turns (A : Board X X) (S : Finset X) : Wt X :=
  fun i j => pairs (meetOff A S i j)
def through (A : Board X X) (S T : Finset X) : Wt X :=
  fun i j => meetOff A S i j * meetOff A T i j

lemma meetOn_nn (A : Board X X) (S : Finset X) : nn (meetOn A S) :=
  fun _ _ => Int.natCast_nonneg _
lemma meetOff_nn (A : Board X X) (S : Finset X) : nn (meetOff A S) := by
  intro i j
  unfold meetOff; split
  · exact le_rfl
  exact meetOn_nn _ _ _ _
lemma meetOn_sym (A : Board X X) (S : Finset X) : Sym (meetOn A S) := by
  intro i j
  simp [meetOn,inter_comm (A i) (A j)]
lemma meetOff_sym (A : Board X X) (S : Finset X) : Sym (meetOff A S) := by
  intro i j
  simp only [meetOff,eq_comm (a:=i),meetOn_sym A S i j]
lemma turns_sym (A : Board X X) (S : Finset X) : Sym (turns A S) :=
  fun i j => congrArg pairs (meetOff_sym A S i j)
lemma turns_nn (A : Board X X) (S : Finset X) : nn (turns A S) :=
  fun _ _ => pairs_nn _
lemma through_nn (A : Board X X) (S T : Finset X) : nn (through A S T) :=
  fun i j => mul_nonneg (meetOff_nn _ _ i j) (meetOff_nn _ _ i j)
lemma tax_sym (A : Board X X) : Sym (tax A) := by
  intro i j; simp [tax,flip_R A i j]
lemma meetOn_sum (A : Board X X) (T : Finset X) (i j : X) :
    meetOn A T i j = ∑ x ∈ T, line A i x * line A j x := by
  unfold meetOn
  unfold line
  rw [inc_sum,inter_comm T,inter_right_comm,inter_comm _ (A j),card_inter_sum]
  rfl
lemma meetOff_cut (A : Board X X) (S : Finset X) (i j : X) :
    meetOff A (univ \ S) i j + meetOff A S i j = meetOff A univ i j := by
  unfold meetOff
  split
  · simp
  simp only [meetOn_sum]
  exact sum_sdiff (subset_univ _)

lemma meetOff_mono (A : Board X X) (h : S ⊆ T) (i j : X) :
    meetOff A S i j ≤ meetOff A T i j := by
  unfold meetOff; split
  · exact le_rfl
  exact Int.ofNat_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) h))

lemma repeat_off (A : Board X X) (i j : X) :
    R A i j = max (meetOff A univ i j - 1) 0 := by
  by_cases h : i=j
  · subst j; norm_num [meetOff]
  simp [R,meetOff,h,meetOn]

lemma turns_full (A : Board X X) (i j : X) :
    turns A univ i j = tax A i j + 2 * R A i j := by
  rw [turns,tax,repeat_off,pairs]
  have hh := meetOff_nn A univ i j
  by_cases h : 0 < meetOff A univ i j
  · rw [max_eq_left (by omega : 0 ≤ meetOff A univ i j - 1)]; ring
  rw [show meetOff A univ i j = 0 by omega]
  norm_num

end Full

end
end HMY
