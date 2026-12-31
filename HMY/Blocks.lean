module

public import HMY.Weld
public import HMY.StrongTrace
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

open Sum
variable {C : Board (X ⊕ Y) (X ⊕ Y)}

def oldBlock (C : Board (X ⊕ Y) (X ⊕ Y)) : Board X X := fun i => (C (inl i)).toLeft
def newBlock (C : Board (X ⊕ Y) (X ⊕ Y)) : Board Y Y := fun j => (C (inr j)).toRight
def joins (C : Board (X ⊕ Y) (X ⊕ Y)) : Board X Y := fun i => (C (inl i)).toRight

@[simp] lemma old_mem {i j : X} : j ∈ oldBlock C i ↔ inl j ∈ C (inl i) := mem_toLeft
@[simp] lemma new_mem {i j : Y} : j ∈ newBlock C i ↔ inr j ∈ C (inr i) := mem_toRight

lemma mark_split (hs : dual C = C) (hr : Regular q C) :
    marks (oldBlock C) - marks (newBlock C) =
    ((Fintype.card X:ℤ) - Fintype.card Y)*(q+1) := by
  have hn (j : Y) : dual (joins C) j = (C (inr j)).toLeft := by
    ext i
    rw [mem_dual,mem_toLeft,joins,mem_toRight]
    exact sym_mem hs
  have hx : marks (oldBlock C) + marks (joins C) = (Fintype.card X:ℤ)*(q+1) := by
    unfold marks
    rw [← sum_add_distrib]
    have he (i : X) : (#(oldBlock C i):ℤ) + #(joins C i) = q+1 := by
      rw [oldBlock,joins,← Nat.cast_add,card_toLeft_add_card_toRight]
      rw [deg_f q C,hr.1,sub_zero]
    simp_rw [he]
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hy : marks (dual (joins C)) + marks (newBlock C) = (Fintype.card Y:ℤ)*(q+1) := by
    unfold marks
    rw [← sum_add_distrib]
    have he (j : Y) : (#(dual (joins C) j):ℤ) + #(newBlock C j) = q+1 := by
      rw [hn,newBlock,← Nat.cast_add,card_toLeft_add_card_toRight]
      rw [deg_f q C,hr.1,sub_zero]
    simp_rw [he]
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [marks_dual] at hy
  linarith

lemma loop_cut (C : Board (X ⊕ Y) (X ⊕ Y)) :
    (#(loops C):ℤ) ≤ (#(loops (oldBlock C)):ℤ) + Fintype.card Y := by
  have hs : loops C ⊆ (loops (oldBlock C)).disjSum (univ : Finset Y) := by
    rintro (x|j) hx
    · exact inl_mem_disjSum.mpr (mem_loops.mpr (old_mem.mpr (mem_loops.mp hx)))
    · exact inr_mem_disjSum.mpr (mem_univ _)
  have := card_le_card hs
  rw [card_disjSum,card_univ] at this
  omega

lemma old_sym (hs : dual C = C) : dual (oldBlock C) = oldBlock C := by
  apply sym_of_mem
  exact fun _ _ h => old_mem.mpr ((sym_mem hs).mp (old_mem.mp h))
lemma new_sym (hs : dual C = C) : dual (newBlock C) = newBlock C := by
  apply sym_of_mem
  exact fun _ _ h => new_mem.mpr ((sym_mem hs).mp (new_mem.mp h))

lemma old_free (hc : Free C) : Free (oldBlock C) := by
  apply free_of_rect
  intro i j p x hij hpx hp hx hp' hx'
  exact hpx (Sum.inl.inj (hc.rect (fun e => hij (Sum.inl.inj e)) (old_mem.mp hp)
    (old_mem.mp hx) (old_mem.mp hp') (old_mem.mp hx')))
lemma new_free (hc : Free C) : Free (newBlock C) := by
  apply free_of_rect
  intro i j p x hij hpx hp hx hp' hx'
  exact hpx (Sum.inr.inj (hc.rect (fun e => hij (Sum.inr.inj e)) (new_mem.mp hp)
    (new_mem.mp hx) (new_mem.mp hp') (new_mem.mp hx')))

lemma small_block (hc : Free C) (hs : dual C = C) (ht : Fintype.card Y ≤ 3) :
    marks (newBlock C) ≤ 2*(Fintype.card Y:ℤ) := by
  let P := newBlock C
  have hsz : (Fintype.card Y:ℤ) = (1:ℤ)^2 + 1 + 1 + ((Fintype.card Y:ℤ) - 3) := by omega
  have he := f_square (new_free hc) (new_sym hs) hsz
  have hm : 0 ≤ ∑ y, (f 1 P y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [deficit_eq] at he
  unfold P at hm
  nlinarith [show (Fintype.card Y:ℤ) ≤ 3 by omega]

lemma model_edges (g : Simple G) (sz : (Fintype.card X:ℤ) = q^2+q+1)
    (hf : Free C) (hs : dual C = C) (hr : Regular q C)
    (he : ∀ x y, y ∈ G x → inl y ∈ C (inl x))
    (ht : Fintype.card Y ≤ 3) :
    marks G + (#(loops (oldBlock C)):ℤ) ≤ target q +
    (1-(Fintype.card Y:ℤ))*(q+1) + 2*(Fintype.card Y:ℤ) := by
  have hu : Enlarge G (offDiag (oldBlock C)) :=
    fun x _ hy => mem_offDiag.mpr ⟨g.ne hy,old_mem.mpr (he x _ hy)⟩
  have hm := marks_mono hu
  have hc := mark_split hs hr
  rw [sz] at hc
  have := (off_looped (old_free hf) (old_sym hs)).loop_sum
  unfold target
  linarith only [small_block hf hs ht,hm,hc,this]

end
end HMY
