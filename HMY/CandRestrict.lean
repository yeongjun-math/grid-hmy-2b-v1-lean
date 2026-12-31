module

public import HMY.CandChoice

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


lemma sub_meet (h : Enlarge B A) (S : Finset X) (i j : X) :
    meetOff B S i j ≤ meetOff A S i j := by
  unfold meetOff
  split
  · exact le_rfl
  exact Int.ofNat_le.mpr (card_le_card (inter_subset_inter
    (inter_subset_inter (h i) (h j)) (Subset.refl _)))

lemma sub_turns (h : Enlarge B A) (S : Finset X) (i j : X) :
    turns B S i j ≤ turns A S i j :=
  pairs_mono (meetOff_nn B S i j) (sub_meet h S i j)

lemma sub_repeat (h : Enlarge B A) (i j : X) : R B i j ≤ R A i j := by
  rw [repeat_off,repeat_off]
  have := sub_meet h univ i j
  omega

lemma sub_tax (h : Enlarge B A) (i j : X) : tax B i j ≤ tax A i j := by
  have hh := pairs_mono (R_nn B i j) (sub_repeat h i j)
  unfold tax
  unfold pairs at hh
  linarith only [hh]

lemma sub_tax_total (h : Enlarge B A) : wt (tax B) ≤ wt (tax A) :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => sub_tax h _ _

lemma sub_unique (h : Enlarge B A) (hs : uniqueOn A S) : uniqueOn B S := by
  intro i hi j hj
  exact le_antisymm ((sub_repeat h i j).trans_eq (hs i hi j hj)) (R_nn B i j)

lemma sub_mixed (h : Enlarge B A) (J L : Finset X) (i j : X) :
    through B J L i j ≤ through A J L i j :=
  mul_le_mul (sub_meet h J i j) (sub_meet h L i j) (meetOff_nn B L i j) (meetOff_nn A J i j)

lemma sub_tile {D E : Wt X} (h : ∀ i j, D i j ≤ E i j) (S T : Finset X) :
    tile D S T ≤ tile E S T := sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _

lemma sub_pieces (h : Enlarge B A) (J S T : Finset X) :
    tile (turns A (univ \ J)) S T + 2*tile (through A J (univ \ J)) S T +
      tile (turns B univ) S T ≤ tile (turns B (univ \ J)) S T +
        2*tile (through B J (univ \ J)) S T + tile (turns A univ) S T := by
  have hh (D : Board X X) :
      tile (turns D univ) S T = tile (turns D (univ \ J)) S T +
        tile (turns D J) S T + 2*tile (through D J (univ \ J)) S T := by
    simp only [tile,stripe,split_turns D J,sum_add_distrib,← mul_sum]
  rw [hh,hh]
  linarith only [sub_tile (sub_turns h J) S T]

end Full

end
end HMY
