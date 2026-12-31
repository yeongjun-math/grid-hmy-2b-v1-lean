module

public import HMY.CandRestrict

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


/-- Count only cycles with a single vertex in J. Opposite pairs give four
orientations of every erased ordered cross term. -/
lemma unique_erased (g : Plain A) (b : Plain B) (h : Enlarge B A) (J : Finset X) :
    (#(squares B):ℤ) + 4*tile (turns A (univ \ J)) J (univ \ J) ≤
      (#(squares A):ℤ) + 4*tile (turns B (univ \ J)) J (univ \ J) := by
  let L := univ \ J
  have dis : Disjoint J L := disjoint_sdiff_self_right
  have h₁ := sub_pieces h J L L
  rw [through_switch g L dis,through_switch b L dis] at h₁
  rw [← turn_total b,← turn_total g,wt_partition (turns_sym B univ) J,
    wt_partition (turns_sym A univ) J]
  linarith only [h₁,sub_pieces h J J L,sub_tile (sub_turns h univ) J J,
    sub_tile (sub_turns h L) L L,sub_tile (sub_mixed h J L) J L]

lemma turn_lower (A : Board X X) (J : Finset X) (i j : X) :
    2*R A i j ≤ turns A (univ \ J) i j + 2*meetOn A J i j := by
  have ha : meetOff A J i j ≤ meetOn A J i j := by
    unfold meetOff; split
    · exact meetOn_nn A J i j
    exact le_rfl
  have he := meetOff_cut A J i j
  rw [repeat_off]
  rcases max_choice (meetOff A univ i j-1) 0 with e|e <;> rw [e]
  · unfold turns
    have h := pairs_nn (meetOff A (univ \ J) i j-1)
    unfold pairs at *
    linarith only [ha,h,he]
  linarith only [turns_nn A (univ \ J) i j,meetOn_nn A J i j]

lemma minimum_turns (A : Board X X) (J L : Finset X) :
    2*tile (R A) J L ≤ tile (turns A (univ \ J)) J L + 2*tile (meetOn A J) J L := by
  have h := sum_le_sum (s:=J) fun i _ => sum_le_sum (s:=L) fun j _ => turn_lower A J i j
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

lemma turn_cap (A : Board X X) (J S : Finset X) :
    tile (turns A J) S J ≤ ∑ i ∈ S, row (turns A univ) i := by
  apply sum_le_sum
  intro i _
  apply le_trans _ (stripe_le (turns_nn A univ) J i)
  exact sum_le_sum fun j _ => pairs_mono (meetOff_nn A J i j)
    (meetOff_mono A (subset_univ J) i j)

end Full

end
end HMY
