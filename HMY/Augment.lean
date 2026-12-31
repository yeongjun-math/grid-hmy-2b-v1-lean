module

public import HMY.Families

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- Add an unlooped point, giving it exactly the old neighbors in S. -/
def addPoint (B : Board X X) (S : Finset X) : Board (Option X) (Option X)
  | none => S.image some
  | some x => if x ∈ S then insert none ((B x).image some) else (B x).image some

variable {S T : Finset X}
@[simp] lemma point_nn : (none : Option X) ∉ addPoint B S none := by simp [addPoint]
@[simp] lemma point_sn {x : X} : some x ∈ addPoint B S none ↔ x ∈ S := by simp [addPoint]
@[simp] lemma point_ns {x : X} : none ∈ addPoint B S (some x) ↔ x ∈ S := by
  by_cases h : x ∈ S <;> simp [addPoint,h]
@[simp] lemma point_ss {x y : X} : some y ∈ addPoint B S (some x) ↔ y ∈ B x := by
  by_cases h : x ∈ S <;> simp [addPoint,h]

lemma point_sym (hs : dual B = B) (S : Finset X) :
    dual (addPoint B S) = addPoint B S := by
  apply sym_of_mem
  rintro (_|i) (_|j) <;> simp
  exact (sym_mem hs).mp

lemma point_free (hB : Free B) (hs : dual B = B) (p : Packing B S) :
    Free (addPoint B S) := by
  have hmix (i : X) : #(addPoint B S none ∩ addPoint B S (some i)) ≤ 1 := by
    apply card_le_one.mpr
    rintro (_|x) hx (_|y) hy <;> simp only [mem_inter,point_nn,point_sn,point_ss] at hx hy
    · exact False.elim hx.1
    · exact False.elim hx.1
    · exact False.elim hy.1
    exact congrArg some (card_le_one.mp (p.one hs i)
      x (mem_inter.mpr hx.symm) y (mem_inter.mpr hy.symm))
  rintro (_|i) (_|j) hn
  · exact False.elim (hn rfl)
  · exact hmix j
  · rw [inter_comm]; exact hmix i
  have hij : i ≠ j := fun e => hn (congrArg some e)
  apply card_le_one.mpr
  rintro (_|x) hx (_|y) hy <;> simp only [mem_inter,point_ns,point_ss] at hx hy
  · rfl
  · exact False.elim (disj_at (p i hx.1 j hx.2 hij) hy.1 hy.2)
  · exact False.elim (disj_at (p i hy.1 j hy.2 hij) hx.1 hx.2)
  · exact congrArg some (hB.rect hij hx.1 hy.1 hx.2 hy.2)

lemma second_packing (B : Board X X) (S : Finset X) (p : Packing B T) :
    Packing (addPoint B S) ((T \ S).image some) := by
  intro i hi0 j hj0 hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi0
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hj0
  have he := p i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 (fun h => hn (congrArg some h))
  apply eq_empty_iff_forall_notMem.mpr
  rintro (_|x) hx
  · exact (mem_sdiff.mp hi).2 (point_ns.mp (mem_inter.mp hx).1)
  · exact disj_at he (point_ss.mp (mem_inter.mp hx).1) (point_ss.mp (mem_inter.mp hx).2)

lemma f_new (q : ℤ) (B : Board X X) (S : Finset X) :
    f q (addPoint B S) none = q+1-(#S : ℤ) := by
  simp only [f,addPoint,card_image_of_injective _ (Option.some_injective _)]

lemma f_old (q : ℤ) (B : Board X X) (S : Finset X) (i : X) :
    f q (addPoint B S) (some i) = f q B i - if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S <;> simp [f,addPoint,hi,card_image_of_injective _ (Option.some_injective _)]
  omega

lemma def_new (q : ℤ) (B : Board X X) (S : Finset X) :
    deficit q (addPoint B S) = deficit q B + (q+1) - 2*(#S : ℤ) := by
  rw [deficit,Fintype.sum_option,f_new]
  simp_rw [f_old]
  rw [sum_sub_distrib,sum_boole,← deficit]
  simp
  omega

lemma card_new (sz : (Fintype.card X : ℤ) = q^2+q+1+h) :
    (Fintype.card (Option X) : ℤ) = q^2+q+1+(h+1) := by
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,sz]
  omega

lemma full_same (en : Enlarge A B) (hr : Regular q B) {i : X} (hi : f q A i = 0) :
    B i = A i := by
  symm
  apply eq_of_subset_of_card_le (en i)
  have := hr.1 i
  unfold f at hi this
  omega

lemma complete_cost (hs : dual B = B) (hb : Free B) (hn : ∀ i, 0 ≤ f q B i)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h)
    (w : Large q) (h₁ : 0 ≤ h) (h₂ : h ≤ 3) (hd : deficit q B ≤ 10^20) :
    Completes q B (fill B) ∧ dual (fill B) = fill B ∧
      ∀ i, f q B i ≤ (#(thin q B) : ℤ) := by
  have bd : Bounded q B := ⟨hn,by rw [hs]; exact hn⟩
  have hq := w.base
  have he := (completion hb bd sz sz h₁ (by omega) (by nlinarith)).1
  have hm := symmetric_fill B hs
  refine ⟨he,hm,?_⟩
  intro i
  have ht : fill B i \ B i ⊆ thin q B := by
    intro p hp
    obtain ⟨hp,hnp⟩ := mem_sdiff.mp hp
    rw [mem_thin]
    by_contra! h
    have hs' := full_same he.1 he.2.2 (le_antisymm h (hn p))
    have hh := (sym_mem hm).mp hp
    rw [hs'] at hh
    exact hnp ((sym_mem hs).mp hh)
  have := card_le_card ht
  have hf := int_sub_card (fill B i) (B i)
  rw [inter_eq_right.mpr (he.1 i)] at hf
  have := he.2.2.1 i
  unfold f at *
  omega


end
end HMY
