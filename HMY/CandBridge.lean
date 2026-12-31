module

public import HMY.CandConcentration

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


/-- A four-cycle through the oriented edge i,j, with both remaining vertices
outside S. The value is zero when that edge is absent. -/
def bridge (A : Board X X) (S : Finset X) : Wt X :=
  front A (block A (univ \ S) (meetOn A (univ \ S)))

lemma bridge_nn (A : Board X X) (S : Finset X) : nn (bridge A S) :=
  front_nn A (block_nn A _ (meetOn_nn A _))

lemma bridge_off (S : Finset X) (hi : j ∉ A i) : bridge A S i j = 0 :=
  front_off hi _

lemma block_switch (g : Plain A) (S J : Finset X) (i j : X) :
    block A S (meetOn A J) i j = block A J (meetOn A S) j i := by
  simp only [block,meetOn_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  rw [line_sym g b a]; ring

lemma bridge_sym (g : Plain A) (S : Finset X) : Sym (bridge A S) := by
  intro i j
  change line A i j * block _ _ _ _ _ = line A j i * block _ _ _ _ _
  rw [line_sym g i j,block_switch g]

lemma sub_bridge (h : Enlarge B A) (S : Finset X) (i j : X) :
    bridge B S i j ≤ bridge A S i j := by
  by_cases hj : j ∈ B i
  · rw [bridge,front_on hj,bridge,front_on (h i hj),block_set,block_set]
    apply le_trans _ (weight_mono (w:=fun x => meetOn A (univ \ S) x j)
      (fun _ => meetOn_nn A _ _ _) (inter_subset_inter (h i) (Subset.refl _)))
    exact sum_le_sum fun x _ => Int.ofNat_le.mpr (card_le_card (inter_subset_inter
      (inter_subset_inter (h x) (h j)) (Subset.refl _)))
  rw [bridge_off S hj]
  exact bridge_nn A _ i j

lemma bridge_on (g : Plain A) (S : Finset X) (w l : X) :
    ∑ v ∈ S, line A v w * line A v l = meetOn A S l w := by
  rw [meetOn_sum]
  apply sum_congr rfl; intro v _
  rw [line_sym g v w,line_sym g v l,mul_comm]

lemma bridge_count (g : Plain A) (S : Finset X) :
    tile (bridge A S) S S = tile (through A S (univ \ S)) (univ \ S) S := by
  let L := univ \ S
  have he (w : X) (hw : w ∈ S) :
      ∑ v ∈ S, bridge A S v w = ∑ l ∈ L, through A S L l w := by
    change ∑ v ∈ S, line A v w * block A L (meetOn A L) v w = _
    simp only [block,mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl; intro l hl
    have hn : l ≠ w := fun e => (mem_sdiff.mp hl).2 (e.symm ▸ hw)
    rw [← sum_mul,bridge_on g,through,meetOff,meetOff,ite_eq_right hn,ite_eq_right hn]
  unfold tile stripe
  rw [sum_comm,sum_congr rfl he,sum_comm]

end Full

end
end HMY
