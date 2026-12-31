module

public import HMY.CandTraffic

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

lemma rare_abnormal :
    (#(abnormal A (coreSet q A S)):ℤ) ≤ 3000*b₀*q := by
  let Z := coreSet q A S
  let T := clean A S ∩ abnormal A Z
  have h₁ : (#T:ℤ) ≤ ∑ x ∈ clean A S, |touch A Z x - 1| := by
    have he (x : X) (hx : x ∈ T) : 1 ≤ |touch A Z x - 1| := by
      have ht : 2 ≤ touch A Z x := (mem_filter.mp (mem_inter.mp hx).2).2
      rw [abs_eq_max_neg]; omega
    have hh := isum_lo he
    rw [mul_one] at hh
    exact hh.trans (weight_mono (fun x => abs_nonneg _) inter_subset_left)
  have h₂ : (#(abnormal A Z):ℤ) ≤ (#(univ \ clean A S):ℤ) + #T := by
    apply cover_card
    intro x hx
    by_cases hc : x ∈ clean A S
    · exact Or.inr (mem_inter.mpr ⟨hc,hx⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,hc⟩)
  unfold Z at h₁ h₂
  linarith only [h₁,h₂,p.clean_dist,p.clean_count p.step,
    mul_le_mul_of_nonneg_left p.z_tight p.pos.le,p.smallS,p.reduce,p.refine_q,p.pos,
    mul_pos p.dp p.pos,mul_pos p.ep p.pos]

lemma rare_traffic :
    ∑ i ∈ univ \ S, traffic A (coreSet q A S) i ≤ 7000*b₀*q := by
  let Z := coreSet q A S
  let T := (univ \ S) ∩ abnormal A Z
  have he : ∑ i ∈ univ \ S, traffic A Z i = ∑ i ∈ T, traffic A Z i := by
    symm
    apply sum_subset inter_subset_left
    intro i hi hn
    exact traffic_off (fun h => hn (mem_inter.mpr ⟨hi,h⟩))
  have ht : T ⊆ univ \ S := inter_subset_left
  have hl : tile (R A) T (univ \ S) ≤ (#T:ℤ) := by
    simpa [tile,stripe] using isum_hi (s:=T) (fun i hi => p.thin i (ht hi))
  have hu := tile_split (R A) T S
  change _ = tile (R A) T univ at hu
  have hh := (tile_mono (R_nn A) ht (Subset.refl S)).trans (p.crossing p.step)
  have hv : (#T:ℤ) ≤ 3000*b₀*q :=
    (Int.ofNat_le.mpr (card_le_card inter_subset_right)).trans p.rare_abnormal
  change ∑ i ∈ univ \ S, traffic A Z i ≤ _
  linarith only [he,hl,hu,hh,hv,p.traffic_cap Z T,p.first_terms.2.2.2,p.reduce,p.refine_q,
    mul_pos p.dp p.pos,mul_pos p.ep p.pos]

lemma rare_core :
    tile (R A) (S \ coreSet q A S) univ ≤ 5*b₀*q := by
  have hh := tile_split (R A) (S \ coreSet q A S) S
  change _ = tile (R A) (S \ coreSet q A S) univ at hh
  have ht := tile_mono (R_nn A)
    (show S \ coreSet q A S ⊆ S from sdiff_subset) (Subset.refl (univ \ S))
  rw [tile_flip (R_sym A) S (univ \ S)] at ht
  linarith only [ht,hh,p.crossing p.step,p.outside_core,p.refine_q,mul_pos p.ep p.pos]

lemma total_traffic :
    ∑ i ∈ univ \ coreSet q A S, traffic A (coreSet q A S) i ≤ 7100*b₀*q := by
  have ht : univ \ coreSet q A S ⊆ (univ \ S) ∪ (S \ coreSet q A S) := by
    intro i hi
    by_cases h : i ∈ S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hi).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  let g := traffic A (coreSet q A S)
  have hu := weight_mono (traffic_nn A (coreSet q A S)) ht
  have he := sum_union_inter (f:=g) (s₁:=univ \ S) (s₂:=S \ coreSet q A S)
  have hh := sum_nonneg (s:=(univ \ S) ∩ (S \ coreSet q A S)) (f:=g)
    fun _ _ => traffic_nn _ _ _
  unfold g at he hh
  linarith only [hu,he,hh,p.rare_traffic,p.traffic_cap (coreSet q A S) (S \ coreSet q A S),
    p.rare_core,p.first_terms.2.2.2,p.db,mul_pos p.dp p.pos]

lemma external_pairs :
    ∑ i ∈ univ \ coreSet q A S, pairs (touch A (coreSet q A S) i) ≤ 7200*b₀*q := by
  linarith only [p.traffic_order (coreSet q A S) (univ \ coreSet q A S),p.total_traffic,
    p.almost_clique,mul_pos p.bp p.pos]

lemma load_lb :
    2*q^2 ≤ (∑ i ∈ coreSet q A S, (touch A (coreSet q A S) i)^2) + 7400*b₀*q := by
  have hh := (abs_le.mp p.many_core).1
  linarith only [p.external_pairs,p.meet_floor (coreSet q A S),p.almost_clique,
    mul_le_mul_of_nonneg_right hh p.pos.le,sq_nonneg ((#(coreSet q A S):ℤ)-q),
    mul_pos p.bp p.pos]

end Refined

end Full

end
end HMY
