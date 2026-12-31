module

public import HMY.Packing

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


structure Family (q : ℤ) (B : Board X X) (T : Finset X) : Prop where
  pack : Packing B T
  sub : T ⊆ thin q B
  low : q-10^18 ≤ (#T : ℤ)
  high : (#T : ℤ) ≤ q+1
structure TwoFamilies (q : ℤ) (B : Board X X) (T U : Finset X) : Prop where
  fst : Family q B T
  snd : Family q B U
  together : T ∪ U = thin q B
  overlap : T ∩ U = doubles q B

lemma TwoFamilies.flip {T U : Finset X} (e : TwoFamilies q B T U) : TwoFamilies q B U T :=
  ⟨e.snd,e.fst,by rw [union_comm,e.together],by rw [inter_comm,e.overlap]⟩

namespace Budget
variable (d : Budget q h G B)
include d
lemma one_pack (p : Packing B (thin q B)) (hs : (thin q B).Nonempty) :
    Family q B (thin q B) ∧ doubles q B = ∅ := by
  have ht := d.packing_lim p
  obtain ⟨i,hi⟩ := hs
  have := d.a.gap_pos hi
  have := card_le_card (show gaps q B i ⊆ thin q B from inter_subset_right)
  refine ⟨⟨p,Subset.refl _,by omega,ht⟩,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := d.a.gap_lo x
  rw [mem_doubles.mp hx] at he
  have := card_le_card (show gaps q B x ⊆ thin q B from inter_subset_right)
  have := d.a.w.base
  omega

lemma two_packs (hp : ¬ Packing B (thin q B)) :
    ∃ T U, TwoFamilies q B T U := by
  have h0 := hp
  unfold Packing at hp
  push Not at hp
  obtain ⟨x,hx,y,hy,hn,hxy⟩ := hp
  obtain ⟨A,ha,ht,hc⟩ := d.big_pack hx hy hn (ne_empty_iff_nonempty.mpr hxy)
  obtain ⟨T,hAT,hT,hp,hm⟩ := pack_extend ha ht
  have hl := card_le_card hAT
  have hd : doubles q B ⊆ T := by
    intro i hi
    by_contra he
    obtain ⟨j,hj,hn⟩ := hm i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,he⟩)
    exact hn (d.double_meets_all hi (hT hj) (fun e => he (e.symm ▸ hj)))
  let S := thin q B \ T
  have outside (i : X) (hi : i ∈ S) : #(gaps q B i ∩ T) ≤ 29 := by
    obtain ⟨j,hj,hn⟩ := hm i hi
    have hij : i ≠ j := fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hj)
    have ht : gaps q B i ∩ T ⊆ insert j (gaps q B i ∩ gaps q B j) := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      by_cases he : z = j
      · exact mem_insert.mpr (Or.inl he)
      have ha : z ∈ gaps q B j := mem_inter.mpr
        ⟨mem_miss.mpr ⟨he,hp _ hj _ hz' (Ne.symm he)⟩,hT hz'⟩
      exact mem_insert_of_mem (mem_inter.mpr ⟨hz,ha⟩)
    have := card_le_card ht
    have := card_insert_le j (gaps q B i ∩ gaps q B j)
    have := d.a.short_common hij hn
    omega
  have hs : S.Nonempty := by
    by_contra! he
    have h' : thin q B ⊆ T := by
      intro i hi
      by_contra hh
      have hx : i ∈ S := mem_sdiff.mpr ⟨hi,hh⟩
      simp [he] at hx
    exact h0 (hp.sub h')
  have hcS : (#S : ℤ) ≤ q + 10^17 := by
    have he := int_sub_card (thin q B) T
    rw [inter_eq_right.mpr hT] at he
    have := d.thin_lim
    unfold S
    omega
  have lower (i : X) (hi : i ∈ S) : q - 10^17 ≤ (#(gaps q B i \ T) : ℤ) := by
    have := outside i hi
    have := int_sub_card (gaps q B i) T
    have := d.a.gap_pos (mem_sdiff.mp hi).1
    omega
  have hsub (i : X) : gaps q B i \ T ⊆ S :=
    fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩
  have hS : Packing B S := by
    intro i hi j hj hn
    by_contra hh
    have := two_in (hsub i) (hsub j)
    have := d.a.short_common hn hh
    have := card_le_card (inter_subset_inter (show gaps q B i \ T ⊆ gaps q B i from sdiff_subset)
      (show gaps q B j \ T ⊆ gaps q B j from sdiff_subset))
    have := lower i hi
    have := lower j hj
    have := d.a.w.base
    omega
  let U := S ∪ doubles q B
  have hU : U ⊆ thin q B := union_subset sdiff_subset (filter_subset _ _)
  have hP : Packing B U := by
    intro i hi j hj hne
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp hj with h'|h'
      · exact hS i h j h' hne
      · rw [inter_comm]
        exact d.double_meets_all h' (hU hi) hne.symm
    · exact d.double_meets_all h (hU hj) hne
  obtain ⟨z,hz⟩ := hs
  have hu : q - 10^18 ≤ (#U : ℤ) := by
    have := card_le_card ((hsub z).trans (show S ⊆ U from subset_union_left))
    have := lower z hz
    omega
  refine ⟨T,U,⟨⟨hp,hT,by omega,d.packing_lim hp⟩,
    ⟨hP,hU,hu,d.packing_lim hP⟩,?_,?_⟩⟩
  · apply Subset.antisymm (union_subset hT hU)
    intro i hi
    by_cases ht : i ∈ T
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩))
  · ext i
    simp only [U,S,mem_inter,mem_union,mem_sdiff]
    exact ⟨fun h => h.2.resolve_left (fun hh => hh.2 h.1),
      fun h => ⟨hd h,Or.inr h⟩⟩
end Budget


end
end HMY
