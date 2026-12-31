module

public import HMY.CandNewPart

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

theorem new_holes : Holes q A (trimmed q A S) :=
  p.strong_domain fun _ hi => p.strong_out hi

lemma move_little :
    tile (R A) (univ \ trimmed q A S) (trimmed q A S) ≤ 6*b₀*q := by
  let T := trimmed q A S
  let L := univ \ T
  have he : T \ S ⊆ univ \ S := fun _ hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hs := p.R_small_set he
  have ht := tile_mono (R_nn A) (Subset.refl (T \ S)) (subset_univ L)
  have h₁ : L ∩ S ⊆ S \ coreSet q A S := fun _ hi => mem_sdiff.mpr
    ⟨(mem_inter.mp hi).2,fun h => (mem_sdiff.mp (mem_inter.mp hi).1).2 (core_sub q A S h)⟩
  have h₂ : L \ S ⊆ univ \ S := fun _ hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hh := (tile_mono (R_nn A) h₁ (subset_univ (T ∩ S))).trans p.rare_core
  have hu := (tile_mono (R_nn A) h₂ (show T ∩ S ⊆ S from inter_subset_right)).trans
    (p.crossing p.step)
  have hw : (#(T \ S):ℤ) ≤ 3*q :=
    (Int.ofNat_le.mpr (card_le_card sdiff_subset)).trans p.new_size
  have ha : tile (R A) (T \ S) L + tile (R A) (T ∩ S) L = tile (R A) T L :=
    sum_cut T S (stripe (R A) L)
  have hb : tile (R A) (L \ S) (T ∩ S) + tile (R A) (L ∩ S) (T ∩ S) =
      tile (R A) L (T ∩ S) := sum_cut L S (stripe (R A) (T ∩ S))
  rw [tile_flip (R_sym A) (T ∩ S) L,tile_flip (R_sym A) T L] at ha
  change tile (R A) L T ≤ _
  linarith only [ha,hb,hh,hu,hw,ht,hs,p.small_e,p.refine_q,p.pos]

lemma moved_square :
    ∑ i ∈ univ \ trimmed q A S, ∑ j ∈ trimmed q A S, (R A i j)^2 ≤ 7*b₀*q := by
  let T := trimmed q A S
  let L := univ \ T
  have he : tile (tax A) L T =
      (∑ i ∈ L, ∑ j ∈ T, (R A i j)^2) - tile (R A) L T := by
    simp only [tile,stripe,tax,sum_sub_distrib]
  have hm : tile (R A) L T ≤ 6*b₀*q := p.move_little
  change ∑ i ∈ L, ∑ j ∈ T, (R A i j)^2 ≤ _
  linarith only [he,hm,(tile_le (tax_nn A) L T).trans p.first_terms.2.2.2,
    p.db,mul_pos p.dp p.pos]

end Refined

end Full

end
end HMY
