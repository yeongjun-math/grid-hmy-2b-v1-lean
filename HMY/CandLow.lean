module

public import HMY.CandClub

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

lemma U_small_set (h : T ⊆ univ \ S) :
    tile (U A) T univ ≤ (#T:ℤ) + 22*e*q := by
  let L := univ \ S
  let g := fun i => row (U A) i - ind (clean A S) i
  have hg (i : X) : 0 ≤ g i := by
    unfold g ind
    split
    next hi => rw [clean_U hi]; omega
    rw [sub_zero]; exact (U_nn A).row_nn _
  have hh := weight_mono hg h
  have hi : ∑ i ∈ univ \ S, ind (clean A S) i = (#(clean A S):ℤ) := by
    rw [← sum_ind]
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact ite_eq_right (show i ∉ clean A S from fun h => hi (clean_out h))
  unfold g at hh
  rw [sum_sub_distrib,sum_sub_distrib,hi,← tile_split (U A) (univ \ S) S,p.no_hole] at hh
  have he := isum_hi (s:=T) (fun i _ => ind_le (clean A S) i)
  rw [mul_one] at he
  change ∑ i ∈ T, row (U A) i ≤ _
  linarith only [he,hh,p.missing_upper,(abs_le.mp p.clean_size).1,p.small_e,p.pos]

lemma R_small_set (h : T ⊆ univ \ S) :
    tile (R A) T univ ≤ (#T:ℤ) + 2*e*q := by
  have hi : tile (R A) T (univ \ S) ≤ (#T:ℤ) := by
    simpa [tile,stripe] using isum_hi (s:=T) fun i hi => p.thin i (h hi)
  have hh := tile_split (R A) T S
  change _ = tile (R A) T univ at hh
  linarith only [hi,hh,(tile_mono (R_nn A) h (Subset.refl S)).trans (p.crossing p.step)]

lemma weak_tags (ht : ∀ i ∈ T, i ∉ club q A S ∧ i ∉ coreSet q A S) :
    ∑ i ∈ T, pressure A i ≤ 2*(#T:ℤ) + 5000*b₀*q := by
  have hl : T \ S ⊆ univ \ S := by
    intro i hi; exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hh : T ∩ S ⊆ S \ club q A S := fun i hi =>
    mem_sdiff.mpr ⟨(mem_inter.mp hi).2,(ht _ (mem_inter.mp hi).1).1⟩
  have hz : T ∩ S ⊆ S \ coreSet q A S := fun i hi =>
    mem_sdiff.mpr ⟨(mem_inter.mp hi).2,(ht _ (mem_inter.mp hi).1).2⟩
  have hu := (tile_mono (U_nn A) hh (Subset.refl univ)).trans p.outside_hubs
  have hr := (tile_mono (R_nn A) hz (Subset.refl univ)).trans p.rare_core
  have he : ∑ i ∈ T, pressure A i = tile (U A) T univ + tile (R A) T univ + tile (tax A) T univ := by
    rw [tile,tile,tile,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pressure,stripe,stripe,stripe,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [tag,add_sq,U_sq,mul_assoc,R_U,tax]
    ring
  have hu' := sum_cut T S (U A |> row)
  have hr' := sum_cut T S (R A |> row)
  change tile (U A) (T \ S) univ + tile (U A) (T ∩ S) univ = tile (U A) T univ at hu'
  change tile (R A) (T \ S) univ + tile (R A) (T ∩ S) univ = tile (R A) T univ at hr'
  have hf : (#(T \ S):ℤ) ≤ #T := Int.ofNat_le.mpr (card_le_card sdiff_subset)
  linarith only [he,hu,hr,hu',hr',hf,p.U_small_set hl,p.R_small_set hl,p.refine_q,p.reduce,
    (tile_le (tax_nn A) T univ).trans p.first_terms.2.2.2,mul_pos p.ep p.pos,mul_pos p.dp p.pos]

lemma minor_gap (ht : ∀ i ∈ T, i ∉ club q A S ∧ i ∉ coreSet q A S) :
    ∑ i ∈ T, gap q A i ≤ 4000*b₀ := by
  have he (i : X) (hi : i ∈ T) : gap q A i ≤
      |idx q A S i - ind (coreSet q A S) i| + ind (major A S \ club q A S) i := by
    obtain ⟨ha,hb⟩ := ht i hi
    simp only [gap,abs_eq_max_neg,idx,ind,mem_sdiff,ha,hb,not_false_eq_true,and_true,ite_false]
    split <;> omega
  have h := sum_le_sum he
  rw [sum_add_distrib] at h
  have hh := weight_total (ind_nn (major A S \ club q A S)) T
  rw [sum_ind] at hh
  have ht := weight_total (fun i => abs_nonneg (idx q A S i - ind (coreSet q A S) i)) T
  rw [← tile_ss S (by intro i hi; rw [p.diff_zero hi,abs_zero])] at ht
  linarith only [h,hh,ht,p.z_tight,p.cut_club,p.bp]

end Refined

end Full

end
end HMY
