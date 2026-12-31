module

public import HMY.CandThinNorm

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

def blocked (A : Board X X) (S J : Finset X) :=
  (univ \ S).filter fun i => row (R A) i = 1 ∧ mate A i ∈ univ \ S ∧
    (∀ j, 0 < U A i j → j ∈ J) ∧ touch A J i = 0

lemma blocked_mem (hi : i ∈ blocked A S J) : i ∈ univ \ S := (mem_filter.mp hi).1
lemma blocked_row (hi : i ∈ blocked A S J) : row (R A) i = 1 := (mem_filter.mp hi).2.1
lemma blocked_in (hi : i ∈ blocked A S J) : mate A i ∈ univ \ S := (mem_filter.mp hi).2.2.1
lemma blocked_val (hi : i ∈ blocked A S J) : R A i (mate A i) = 1 :=
  buddy_one (R_nn A) (blocked_row hi)
lemma blocked_ex (hi : i ∈ blocked A S J) (hj : 0 < U A i j) : j ∈ J :=
  (mem_filter.mp hi).2.2.2.1 _ hj
lemma blocked_no (hi : i ∈ blocked A S J) (hj : j ∈ J) (ha : j ∈ A i) : False := by
  have hh : 0 < touch A J i := Int.natCast_pos.mpr (card_pos.mpr ⟨_,mem_inter.mpr ⟨ha,hj⟩⟩)
  rw [(mem_filter.mp hi).2.2.2.2] at hh
  exact (lt_irrefl _ hh)
lemma blocked_sym (hi : i ∈ blocked A S J) (hj : j ∈ blocked A S J) :
    left A (U A) i j = 0 := by
  rw [left_sym (U_sym _)]
  apply sum_eq_zero
  intro x hx
  have hu := U_nn A j x
  by_contra hn
  exact blocked_no hi (blocked_ex hj (by omega)) hx

namespace Cut
variable (p : Cut q A S)
include p

lemma blocked_edge (hi : i ∈ blocked A S J) : mate A i ∈ A i := by
  obtain ⟨x,hx,h⟩ := p.odd_pair (p.complete (blocked_mem hi))
  rcases h with he|he
  · rw [mate,buddy_match (R_nn A) (blocked_row hi).le he]
    exact hx
  exact (blocked_no hi (blocked_ex hi he) hx).elim

lemma blocked_eq (hi : i ∈ blocked A S J) (hj : j ∈ blocked A S J) (he : mate A i = mate A j) :
    i=j := by
  have h₁ : 0 < R A (mate A i) i := by rw [flip_R,blocked_val hi]; norm_num
  have h₂ : 0 < R A (mate A i) j := by rw [he,flip_R,blocked_val hj]; norm_num
  exact p.thin.unique (R_nn A) (blocked_in hi) (blocked_mem hi) (blocked_mem hj) h₁ h₂

lemma blocked_off (hi : i ∈ blocked A S J) (hj : j ∈ blocked A S J)
    (hne : i ≠ j) : mate A j ∉ A i := by
  intro ha
  have he := p.comm_zero (p.complete (blocked_mem hi)) (p.complete (blocked_mem hj))
  rw [rot,rot,blocked_sym hi hj,blocked_sym hj hi,
    single_left (R_nn A) (R_sym A) (blocked_row hj),single_left (R_nn A) (R_sym A)
      (blocked_row hi)] at he
  change line A i (mate A j) - line A j (mate A i) = _ at he
  have hb : mate A i ∈ A j := by
    by_contra hn
    rw [line_on ha,line_off hn] at he; omega
  have hn : mate A i ≠ mate A j := fun h => hne (p.blocked_eq hi hj h)
  have ht : ({mate A i,mate A j}:Finset X) ⊆ A i ∩ A j := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_inter.mpr ⟨p.blocked_edge hi,hb⟩
    exact mem_inter.mpr ⟨ha,p.blocked_edge hj⟩
  have hr : 0 < R A i j := pos_R.mpr ⟨hne,by simpa [hn] using card_le_card ht⟩
  have hy : mate A i = j := buddy_match (R_nn A) (blocked_row hi).le hr
  exact p.plain.diag j (hy ▸ hb)

lemma blocked_bound (J : Finset X) (hn : Root q n) :
    (#(blocked A S J):ℤ) ≤ q*(n+2) := by
  let T := blocked A S J
  let L := T.image (mate A)
  have h₁ : Set.InjOn (mate A) ↑T := fun _ hi _ hj he => p.blocked_eq hi hj he
  have h₂ : #L = #T := card_image_of_injOn h₁
  apply p.thin_bound (fun _ hi => blocked_mem hi) h₂ _ hn
  rw [tile_flip (line_sym p.plain),tile]
  have hh (i : X) (hi : i ∈ T) : stripe (line A) L i ≤ 1 := by
    unfold stripe L
    rw [sum_image h₁,sum_eq_single_of_mem i hi]
    · exact line_le _ _ _
    intro j hj he
    exact line_off (p.blocked_off hi hj (Ne.symm he))
  simpa using isum_hi hh

end Cut

end Full

end
end HMY
