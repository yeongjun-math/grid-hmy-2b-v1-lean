module

public import HMY.LoopMoments

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma single_absolute (hB : Free B) (hs : dual B = B) {i : X} (hi : i ∈ B i) :
    loops B ∩ B i = {i} := by
  ext j
  refine ⟨fun hj => ?_,fun he => ?_⟩
  · obtain ⟨hl,h⟩ := mem_inter.mp hj
    apply mem_singleton.mpr
    by_contra hn
    exact hn (hB.rect hn (mem_loops.mp hl) ((sym_mem hs).mp h) h hi)
  · rw [mem_singleton.mp he]
    exact mem_inter.mpr ⟨mem_loops.mpr hi,hi⟩

namespace ResidualTwo
variable (a : ResidualTwo q B)
include a

lemma over_zero {z u : X} (hz : loops B ⊆ B z) (hu : u ∈ B z \ loops B) :
    (B u).erase z ⊆ unseen B := by
  intro x hx
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  obtain ⟨huz,hul⟩ := mem_sdiff.mp hu
  rw [mem_unseen,loopNbr,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hl,hy⟩ := mem_inter.mp hy
  have he : u = y := a.free.rect hn ((sym_mem a.sym).mp hx) hy huz (hz hl)
  exact hul (he.symm ▸ hl)

lemma clean_point {z : X} (hb : (#(loops B):ℤ) = q-1) (hz : loops B ⊆ B z) :
    z ∉ B z ∧ z ∉ unseen B := by
  have he : loops B ∩ B z = loops B := inter_eq_left.mpr hz
  have := a.large
  constructor
  · intro hl
    rw [single_absolute a.free a.sym hl] at he
    rw [← he,card_singleton] at hb
    omega
  · rw [mem_unseen,loopNbr,he]; omega

lemma two_points {z : X} (hb : (#(loops B):ℤ) = q-1) (hz : loops B ⊆ B z)
    (hh : (#(unseen B):ℤ) = 2*(q+1)) :
    ∃ u v, u ≠ v ∧ B z \ loops B = {u,v} ∧ u ∈ B v := by
  have hne := a.clean_point hb hz
  have hc : #(B z \ loops B) = 2 := by
    have := card_sdiff_add_card_eq_card hz
    have he := a.reg.1 z
    unfold f at he
    omega
  obtain ⟨u,v,hn,he⟩ := card_eq_two.mp hc
  have hu : u ∈ B z \ loops B := by rw [he]; exact mem_insert_self _ _
  obtain ⟨huz,hul⟩ := mem_sdiff.mp hu
  have hnu : u ≠ z := fun e => hne.1 (e ▸ huz)
  refine ⟨u,v,hn,he,?_⟩
  by_contra hv
  have hm : u ∈ miss B z := by
    refine mem_miss.mpr ⟨hnu,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x hx
    obtain ⟨hx,hux⟩ := mem_inter.mp hx
    have hxu := (sym_mem a.sym).mp hux
    by_cases hl : x ∈ loops B
    · have hxn : x ≠ z := fun e => hne.1 (e ▸ hx)
      have hy := a.free.rect hxn (mem_loops.mp hl) hxu hx huz
      exact hul (hy ▸ hl)
    have h' : x ∈ B z \ loops B := mem_sdiff.mpr ⟨hx,hl⟩
    rw [he,mem_insert,mem_singleton] at h'
    rcases h' with e|e
    · exact hul (mem_loops.mpr (e ▸ hux))
    · exact hv (e ▸ hxu)
  exact hne.2 (a.zero_cap.2 hh z u hm huz)

lemma impossible_concentration (hb : (#(loops B):ℤ) = q-1) : False := by
  obtain ⟨hh,z,hz⟩ := a.concentrate hb
  obtain ⟨u,v,hn,hd,huv⟩ := a.two_points hb hz hh
  have hu : u ∈ B z \ loops B := by rw [hd]; exact mem_insert_self _ _
  have hv : v ∈ B z \ loops B := by rw [hd]; exact mem_insert_of_mem (mem_singleton_self _)
  have hzu := (sym_mem a.sym).mp (mem_sdiff.mp hu).1
  have hzv := (sym_mem a.sym).mp (mem_sdiff.mp hv).1
  let A := (B u).erase z
  let D := (B v).erase z
  have hA : A ⊆ unseen B := a.over_zero hz hu
  have hD : D ⊆ unseen B := a.over_zero hz hv
  have hdj : A ∩ D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h,h'⟩ := mem_inter.mp hx
    exact (mem_erase.mp h).1 (a.free.rect hn (mem_erase.mp h).2 hzu (mem_erase.mp h').2 hzv)
  have ha : (#A:ℤ) = q := by
    have := card_erase_add_one hzu
    have hr := a.reg.1 u
    unfold A
    unfold f at hr
    omega
  have hd : (#D:ℤ) = q := by
    have := card_erase_add_one hzv
    have hr := a.reg.1 v
    unfold D
    unfold f at hr
    omega
  let R := unseen B \ (A ∪ D)
  have hr : #R = 2 := by
    have := card_sdiff_add_card_eq_card (union_subset hA hD)
    have ht := card_union_add_card_inter A D
    rw [hdj,card_empty] at ht
    unfold R
    omega
  have hs : A.erase v ⊆ (insert u R).biUnion (miss B) := by
    intro x hx
    obtain ⟨hxv,hx⟩ := mem_erase.mp hx
    obtain ⟨y,hm,hy⟩ := a.zero_incident (hA hx)
    have h' := miss_comm.mp hm
    have hyz := a.zero_cap.2 hh y x h' ((sym_mem a.sym).mp hy)
    refine mem_biUnion.mpr ⟨y,?_,h'⟩
    have hux := (sym_mem a.sym).mp (mem_erase.mp hx).2
    by_cases he : y = u
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨hyz,?_⟩)
    intro hp
    rcases mem_union.mp hp with h|h
    · exact not_missed hux ((sym_mem a.sym).mp (mem_erase.mp h).2) hm
    · exact he (a.free.rect hxv hy hux (mem_erase.mp h).2 huv)
  have ht := (card_le_card hs).trans card_biUnion_le
  simp only [a.degree_two,sum_const,smul_eq_mul] at ht
  have := card_insert_le u R
  have := card_le_card (show A ⊆ insert v (A.erase v) from by
    intro i hi; by_cases he : i = v
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hi⟩))
  have := card_insert_le v (A.erase v)
  have := a.large
  omega

lemma sharp : q+1 ≤ (#(loops B):ℤ) := by
  have hq := a.large
  have hh := two_trace a.sides (by omega) a.size B a.free a.sym a.reg
  have hl := off_looped a.free a.sym
  obtain ⟨m,hm⟩ := marks_even hl.simple
  have ht : deficit q B = 0 := sum_eq_zero (fun i _ => a.reg.1 i)
  rw [deficit_eq,a.size,hl.loop_sum,hm] at ht
  obtain ⟨k,hk⟩ := a.sides.even
  have he : (#(loops B):ℤ) ≠ q := by
    intro he
    rw [he,hk] at ht
    ring_nf at ht
    omega
  by_contra! hn
  exact a.impossible_concentration (by omega)
end ResidualTwo

/-- A sharper two-trace bound by loop incidences and the odd lag average. -/
theorem strong_trace {q : ℤ} (hq : TwoSides q) (hp : 8 ≤ q)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+2)
    (B : Board X X) (hB : Free B) (hs : dual B = B) (hr : Regular q B) :
    q+1 ≤ (#(loops B):ℤ) :=
  ResidualTwo.sharp ⟨hp,hq,sx,hB,hs,hr⟩


end
end HMY
