module

public import HMY.Weld
public import HMY.RootEst
public import HMY.Augment
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

open Sum

lemma nonnegative_offset (hs : dual B = B) (hb : Free B)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h)
    (w : Large q) (hl : -2 ≤ h) (hd : deficit q B ≤ 10^20) : 0 ≤ h := by
  by_contra! hn
  have ht := f_square hb hs sz
  have hq := w.base
  have hj : 0 ≤ ∑ i, (f q B i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he := mul_le_mul_of_nonneg_right (show h ≤ -1 by omega) (Int.natCast_nonneg (Fintype.card X))
  have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*q+1 by omega)
  nlinarith

def rootRows (q : ℤ) (B : Board X X) (I : Finset X) : Board I X :=
  fun i => rootPart q B I i.val

namespace Roots
variable {I : Finset X} (d : Roots q B I) (a : Tight q h G B)
include d

lemma root_one (x : X) : #(dual (rootRows q B I) x) ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := mem_dual.mp hi
  have hj' := mem_dual.mp hj
  exact Subtype.ext (d.unique i.property (x := x) hi' hj')

include a

lemma weld_free' : Free (weld B (rootRows q B I)) :=
  weld_free a.e.free a.e.sym (fun j => d.pack j.property) d.root_one

lemma old_cost (x : X) :
    0 ≤ f q (weld B (rootRows q B I)) (inl x) ∧
    f q (weld B (rootRows q B I)) (inl x) ≤
      if x ∈ thin q B \ I.biUnion (rootPart q B I) then (3:ℤ) else 0 := by
  rw [weld_lo]
  have ht := d.root_one x
  have hz : x ∈ I.biUnion (rootPart q B I) ↔ 0 < #(dual (rootRows q B I) x) := by
    rw [card_pos]
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
      exact ⟨⟨i,hi⟩, mem_dual.mpr he⟩
    · rintro ⟨i,hi⟩
      have ht' := mem_dual.mp hi
      exact mem_biUnion.mpr ⟨i.val,i.property,ht'⟩
  by_cases hx : x ∈ I.biUnion (rootPart q B I)
  · obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
    have := d.part_one a hi he
    have := hz.mp (mem_biUnion.mpr ⟨i,hi,he⟩)
    split <;> omega
  · have := mt hz.mpr hx
    have := a.lo x
    have := a.three_def x
    simp only [mem_sdiff,mem_thin,hx,not_false_eq_true,and_true]
    split <;> omega

lemma new_cost (j : I) : 0 ≤ f q (weld B (rootRows q B I)) (inr j) ∧
    f q (weld B (rootRows q B I)) (inr j) ≤ 10^18 := by
  rw [weld_new]
  have := d.part_low a j.property
  have := d.part_high a j.property
  unfold rootRows
  omega

lemma weld_deficit : deficit q (weld B (rootRows q B I)) ≤ 10^20 := by
  let D := thin q B \ I.biUnion (rootPart q B I)
  let C := weld B (rootRows q B I)
  have ht : ∑ x, f q C (inl x) ≤ ∑ x, if x ∈ D then (3:ℤ) else 0 :=
    sum_le_sum fun _ _ => (d.old_cost a _).2
  have he : ∑ x, (if x ∈ D then (3:ℤ) else 0) = (#D:ℤ)*3 := by
    rw [← sum_filter, show univ.filter (fun x => x ∈ D) = D by ext; simp, sum_const,nsmul_eq_mul]
  rw [he] at ht
  have hn := isum_hi (w := fun j : I => f q C (inr j)) (s := univ) (a := 10^18)
    (fun j _ => (d.new_cost a j).2)
  rw [card_univ,Fintype.card_coe] at hn
  have := d.rank a
  have hh : (#D:ℤ) ≤ 252 := d.rest_bd a
  change deficit q C ≤ 10^20
  rw [deficit,Fintype.sum_sum_type]
  omega

theorem complete (hu : h ≤ 0) :
    0 ≤ h + (#I:ℤ) ∧
    ∃ C : Board (X ⊕ I) (X ⊕ I), Free C ∧ dual C = C ∧ Regular q C ∧
      ∀ x y, y ∈ G x → inl y ∈ C (inl x) := by
  let A := weld B (rootRows q B I)
  have hl : -2 ≤ h+(#I:ℤ) := by have := a.e.bot; omega
  have hr : h+(#I:ℤ) ≤ 3 := by have := d.rank a; omega
  have sz : (Fintype.card (X ⊕ I):ℤ) = q^2+q+1+(h+(#I:ℤ)) := by
    rw [Fintype.card_sum,Fintype.card_coe,Nat.cast_add,a.e.size]; omega
  have hf := d.weld_free' a
  have hs := weld_sym a.e.sym (rootRows q B I)
  have hm := d.weld_deficit a
  have h0 := nonnegative_offset hs hf sz a.w hl hm
  have hn : ∀ z, 0 ≤ f q A z := by
    rintro (x|i)
    · exact (d.old_cost a x).1
    · exact (d.new_cost a i).1
  obtain ⟨c,cs,_⟩ := complete_cost hs hf hn sz a.w h0 hr hm
  exact ⟨h0,fill A,c.2.1,cs,c.2.2,fun x y hy => c.1 _ (weld_ll.mpr (a.l.en x hy))⟩

end Roots

end
end HMY
