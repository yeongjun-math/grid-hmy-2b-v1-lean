module

public import HMY.CandBridge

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


lemma uniqueOn.no_turns (h : uniqueOn A L) (g : Plain A) (i j : X) :
    turns A L i j = 0 := by
  have h₁ := h.meet g i j
  have h₂ := meetOff_nn A L i j
  unfold turns
  rcases (show meetOff A L i j = 0 ∨ meetOff A L i j = 1 by omega) with e|e <;>
    rw [e,pairs] <;> norm_num

lemma bridge_split (g : Plain A) (h : uniqueOn A (univ \ S)) :
    tile (turns A univ) (univ \ S) S =
      tile (turns A S) (univ \ S) S + 2*tile (bridge A S) S S := by
  rw [bridge_count g]
  simp only [tile,stripe,split_turns A S,h.no_turns g,zero_add,sum_add_distrib,← mul_sum]

lemma bridge_total (g : Plain A) (h : uniqueOn A (univ \ S)) :
    (#(squares A):ℤ) = 4*tile (bridge A S) S S +
      2*tile (turns A S) (univ \ S) S + tile (turns A univ) S S := by
  rw [← turn_total g,wt_partition (turns_sym A univ) S,turn_cost A (univ \ S) (univ \ S),
    h.zero,h.tax0,tile_flip (turns_sym A univ) S (univ \ S),bridge_split g h]
  ring

lemma bridge_bounds (g : Plain A) (h : uniqueOn A (univ \ S)) :
    4*tile (bridge A S) S S ≤ (#(squares A):ℤ) ∧
    (#(squares A):ℤ) ≤ 4*tile (bridge A S) S S + 3*tile (turns A univ) S S := by
  have he := tile_mono (turns_nn A S) (subset_univ (univ \ S)) (subset_univ S)
  rw [turns_switch g univ S] at he
  constructor
  · linarith only [bridge_total g h,tile_nn (turns_nn A S) (univ \ S) S,
      tile_nn (turns_nn A univ) S S]
  linarith only [bridge_total g h,he]

lemma bridge_mass (g : Plain A) (h : uniqueOn A (univ \ S)) :
    2*tile (bridge A S) S S ≤ 2*tile (R A) (univ \ S) S + wt (tax A) := by
  have ht := bridge_split g h
  rw [turn_cost] at ht
  linarith only [ht,tile_nn (turns_nn A S) (univ \ S) S,tile_le (tax_nn A) (univ \ S) S]

lemma bridge_cap (g : Plain A) (h : uniqueOn A (univ \ S)) (i : X) (hj : j ∈ S) :
    bridge A S i j ≤ touch A (univ \ S) i := by
  have hh (l : X) (hl : l ∈ A i ∩ (univ \ S)) : meetOn A (univ \ S) l j ≤ 1 := by
    have hn : l ≠ j := fun e => (mem_sdiff.mp (mem_inter.mp hl).2).2 (e.symm ▸ hj)
    simpa only [meetOff,ite_eq_right hn] using h.meet g l j
  apply (front_le _ (block_nn _ _ (meetOn_nn _ _)) i j).trans
  rw [block_set,touch]
  simpa using isum_hi hh

end Full

end
end HMY
