module

public import HMY.CandSigns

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

lemma cross_cost (hn : Root q n) :
    10000*((∑ i ∈ trimmed q A S \ loose q A S, term q A (trimmed q A S) i) +
      tile (line A) (coreSet q A S \ club q A S) (coreSet q A S)) ≤ q*n := by
  let C := club q A S
  let Z := coreSet q A S
  let T := trimmed q A S
  let J := loose q A S
  let B := Z \ C
  let Q := C \ Z
  let H := major A S \ C
  have ht : Z ⊆ T := core_sub _ _ _
  have hq : Q ⊆ T \ Z := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨club_sub _ _ _ ha,hb⟩
  have hs : T ⊆ C ∪ B ∪ J := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · apply mem_union_left
      by_cases h' : i ∈ C
      · exact mem_union_left _ h'
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left h',h'⟩)
    exact mem_union_right _ h
  have h₁ := tile_join_right (line_nn A) (line_sym p.plain) hs Q
  have h₂ := tile_join_right (line_nn A) (line_sym p.plain) (Subset.refl (C ∪ B)) Q
  have h₃ := tile_subsplit (line_sym p.plain) ht B
  have h₄ := tile_mono (line_nn A) (Subset.refl B) hq
  rw [tile_flip (line_sym p.plain) B Q] at h₄
  have h₅ := tile_mono (line_nn A) (show Q ⊆ T from hq.trans sdiff_subset) (Subset.refl J)
  rw [tile_flip (line_sym p.plain) T J] at h₅
  have h₆ : 10^10*tile (line A) J T ≤ q*n := p.edges_sparse hn p.small_loose
  have h₇ : 10^10*tile (line A) H T ≤ q*n :=
    p.edges_sparse hn (by unfold H C; linarith only [p.cut_club,p.bp])
  have h₈ : tile (line A) Q C ≤ 2*q := by
    apply p.trace_H.trans
    linarith only [p.club_size,p.bdeep,p.bp]
  have h₉ : ∑ i ∈ T \ J, term q A T i =
      (∑ i ∈ Q, term q A T i) + (∑ i ∈ Z, term q A T i) := by
    have he : T \ J = C ∪ Z := trim_diff _ _ _
    have hh : (C ∪ Z) \ Z = Q := by unfold Q; ext; simp
    have hu := sum_sdiff (f:=term q A T) (show Z ⊆ C ∪ Z from subset_union_right)
    rw [he,← hu,hh]
  have hv : (∑ i ∈ Q, term q A T i) ≤ tile (line A) Q T + 2*q := p.term_positive
  have hw : (∑ i ∈ Z, term q A T i) + tile (line A) B T ≤ 202*q + tile (line A) H T :=
    p.term_negative
  change 10000*((∑ i ∈ T \ J, term q A T i) + tile (line A) B Z) ≤ _
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hv,hw,
    mul_le_mul_of_nonneg_left (p.tiny_n hn) p.pos.le,p.pos]

end Refined

end Full

end
end HMY
