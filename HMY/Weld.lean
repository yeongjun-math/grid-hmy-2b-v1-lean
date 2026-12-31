module

public import HMY.Packing
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sum
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

open Sum

/-- Add mutually nonincident rows and columns at the same time. -/
def weld (B : Board X X) (T : Board Y X) : Board (X ⊕ Y) (X ⊕ Y)
  | inl i => (B i).disjSum (dual T i)
  | inr j => (T j).disjSum ∅

variable {T : Board Y X}

@[simp] lemma weld_ll {i j : X} : inl j ∈ weld B T (inl i) ↔ j ∈ B i := by
  simp [weld]
@[simp] lemma weld_lr {i : X} {j : Y} : inr j ∈ weld B T (inl i) ↔ i ∈ T j := by
  simp [weld]
@[simp] lemma weld_rl {i : Y} {j : X} : inl j ∈ weld B T (inr i) ↔ j ∈ T i := by
  simp [weld]
@[simp] lemma weld_rr {i j : Y} : inr j ∉ weld B T (inr i) := by
  simp [weld]

lemma weld_lo (q : ℤ) (B : Board X X) (T : Board Y X) (i : X) :
    f q (weld B T) (inl i) = f q B i - (#(dual T i):ℤ) := by
  rw [f,f,weld,card_disjSum]
  omega

lemma weld_new (q : ℤ) (B : Board X X) (T : Board Y X) (j : Y) :
    f q (weld B T) (inr j) = q+1-(#(T j):ℤ) := by
  rw [f,weld,card_disjSum,card_empty,add_zero]

lemma weld_sym (hs : dual B = B) (T : Board Y X) : dual (weld B T) = weld B T := by
  apply sym_of_mem
  rintro (i|i) (j|j) <;> simp
  exact (sym_mem hs).mp

lemma weld_free (hf : Free B) (hs : dual B = B) (hp : ∀ j, Packing B (T j))
    (hd : ∀ i, #(dual T i) ≤ 1) : Free (weld B T) := by
  have hm (i : X) (j : Y) : #(weld B T (inl i) ∩ weld B T (inr j)) ≤ 1 := by
    apply card_le_one.mpr
    rintro (a|a) ha (b|b) hb <;> simp only [mem_inter,weld_ll,weld_rl,weld_rr,weld_lr] at ha hb
    · exact congrArg inl (card_le_one.mp ((hp j).one hs i) a (mem_inter.mpr ha) b (mem_inter.mpr hb))
    · exact False.elim hb.2
    · exact False.elim ha.2
    · exact False.elim ha.2
  rintro (i|i) (j|j) hn
  · have ne : i ≠ j := fun e => hn (congrArg inl e)
    apply card_le_one.mpr
    rintro (a|a) ha (b|b) hb <;> simp only [mem_inter,weld_ll,weld_lr] at ha hb
    · exact congrArg inl (hf.rect ne ha.1 hb.1 ha.2 hb.2)
    · exact False.elim (disj_at (hp b i hb.1 j hb.2 ne) ha.1 ha.2)
    · exact False.elim (disj_at (hp a i ha.1 j ha.2 ne) hb.1 hb.2)
    · exact congrArg inr (card_le_one.mp (hd i) _ (mem_dual.mpr ha.1) _ (mem_dual.mpr hb.1))
  · exact hm i j
  · rw [inter_comm]; exact hm j i
  · apply card_le_one.mpr
    rintro (a|a) ha (b|b) hb <;> simp only [mem_inter,weld_rl,weld_rr] at ha hb
    · exact False.elim (hn (congrArg inr (card_le_one.mp (hd a) _
        (mem_dual.mpr ha.1) _ (mem_dual.mpr ha.2))))
    · exact False.elim hb.1
    · exact False.elim ha.1
    · exact False.elim ha.1

end
end HMY
