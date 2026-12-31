module

public import HMY.LiftNear

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

def light (q : ℤ) (C : Board X X) (i : X) := i ∈ off (R C) ∧
  8*row (positive C) i ≤ 8*(q+1)*slots C i + (q+1)
instance (q : ℤ) (C : Board X X) (i : X) : Decidable (light q C i) := by
  unfold light; infer_instance
def spots (q : ℤ) (C : Board X X) (i : X) :=
  if light q C i then univ.filter (fun j => 0 < positive C i j) else ∅
def pick (q : ℤ) (C : Board X X) : Wt X := fun i => ind (spots q C i)

lemma pick_nn (q : ℤ) (C : Board X X) : nn (pick q C) := fun _ _ => ind_nn _ _
lemma pick_row (q : ℤ) (C : Board X X) (i : X) :
    row (pick q C) i = (#(spots q C i):ℤ) := sum_ind _

lemma pick_le (q : ℤ) (C : Board X X) (i j : X) : pick q C i j ≤ positive C i j := by
  rw [pick,ind]
  split
  next h =>
    unfold spots at h
    split at h
    · have := (mem_filter.mp h).2
      omega
    simp at h
  exact plus_nn _ _ _

lemma pick_zero (q : ℤ) (h : i ∉ off (R C)) (j : X) : pick q C i j = 0 := by
  have hl : ¬light q C i := fun e => h e.1
  simp [pick,spots,hl,ind]

namespace Near
variable (p : Near q e C)
include p

lemma plus_low : 4*q^2-100*e*q ≤ ∑ i ∈ off (R C), row (positive C) i := by
  have hh (i : X) : (q+1)*(2-errors C i) - 2*(#(C i ∩ off (R C)):ℤ) ≤ row (positive C) i := by
    rw [p.row_mass]
    have ht := p.row_dev i
    rw [abs_le] at ht
    have : 0 ≤ ∑ t, positive C t i := sum_nonneg fun _ _ => plus_nn C _ _
    omega
  have he := sum_le_sum (s := off (R C)) fun i _ => hh i
  rw [sum_sub_distrib,← mul_sum,← mul_sum,p.deficit_off] at he
  have hq := p.pos
  have ht := mul_le_mul_of_nonneg_left p.deficit_low (show 0 ≤ q+1 by omega)
  linarith only [he,ht,p.err_inside,p.eq,hq,p.e_le]

lemma mixed_high : wt (mixed C) ≤ 4*q^2+10000*e*q := by
  have h : ∑ i ∈ off (R C), row (positive C) i ≤ ∑ i ∈ off (R C), row (mixed C) i :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => p.mixed_linear i j
  linarith only [p.plus_low,p.budget (off (R C)),p.err_count,p.r_square,p.eq,h,p.pos]

lemma plus_high : wt (positive C) ≤ 4*q^2+10000*e*q :=
  le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => p.mixed_linear i j) p.mixed_high

lemma keep_hi (i : X) :
    8 * row (pick q C) i ≤ 8 * (q+1) * slots C i + (q+1) := by
  by_cases h : light q C i
  · have ht : row (pick q C) i ≤ row (positive C) i :=
      sum_le_sum fun j _ => pick_le q C i j
    have := h.2
    omega
  rw [pick_row,spots,ite_eq_right h,card_empty]
  have hq := p.pos
  have hn : 0 ≤ slots C i := le_max_right _ _
  have : 0 ≤ 8 * (q+1) * slots C i := by positivity
  omega

lemma keep_four (i : X) : row (pick q C) i ≤ 4*(q+1) := by
  have := p.keep_hi i
  have ht : slots C i ≤ 2 := by unfold slots; have := er_nn C i; omega
  have hq := p.pos
  have := mul_le_mul_of_nonneg_left ht (show 0 ≤ 8*(q+1) by omega)
  omega

lemma pick_cap (j : X) : ∑ i, pick q C i j ≤ 80 :=
  (sum_le_sum fun i _ => pick_le q C i j).trans (p.plus_cap j)

lemma price (i : X) (hi : i ∈ off (R C)) :
    2*row (positive C) i - row (mixed C) i - 17*(80+2*(#(C i ∩ off (R C)):ℤ))
      ≤ row (pick q C) i := by
  by_cases he : light q C i
  · have hh (j : X) : 2*positive C i j - mixed C i j ≤ pick q C i j := by
      have := p.mixed_ge i j
      rw [pick,ind,spots,ite_eq_left he]
      simp only [mem_filter,mem_univ,true_and]
      by_cases hv : 0 < positive C i j
      · rw [ite_eq_left hv]
        nlinarith [sq_nonneg (positive C i j-1)]
      rw [ite_eq_right hv]
      have := mix_nn C i j
      omega
    have h := sum_le_sum (s := univ) fun j _ => hh j
    rw [sum_sub_distrib,← mul_sum] at h
    unfold row
    omega
  have ht := p.row_mass i
  have hp := p.plus_cap i
  have hd := p.row_dev i
  rw [abs_le] at hd
  have hg : 8*(q+1)*slots C i + (q+1) < 8*row (positive C) i :=
    lt_of_not_ge (fun h => he ⟨hi,h⟩)
  have hq := p.pos
  have hm := mul_le_mul_of_nonneg_left (show 2-errors C i ≤ slots C i from le_max_left _ _)
    (show 0 ≤ q+1 by omega)
  have hs := mul_le_mul_of_nonneg_left (show slots C i ≤ 2 by
    unfold slots; have := er_nn C i; omega) (show 0 ≤ q+1 by omega)
  have h₁ : row (positive C) i ≤ 17*(80+2*(#(C i ∩ off (R C)):ℤ)) := by
    linarith only [ht,hp,hd.2,hg,hm,hs]
  have h₂ : row (positive C) i ≤ row (mixed C) i := sum_le_sum fun j _ => p.mixed_linear i j
  have := (pick_nn q C).row_nn i
  omega


lemma keep_low : 4*q^2-20000*e*q ≤ wt (pick q C) := by
  let T := off (R C)
  have h := sum_le_sum (s := T) (fun i hi => p.price i hi)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  have hp := weight_total (pick_nn q C).row_nn T
  have hm := weight_total (mix_nn C).row_nn T
  change _ ≤ wt (pick q C) at hp
  change _ ≤ wt (mixed C) at hm
  unfold T at *
  linarith only [h,hp,hm,p.mixed_high,p.plus_low,p.err_count,p.eq,p.err_inside,p.pos]

lemma keep_high : wt (pick q C) ≤ 4*q^2+10000*e*q :=
  le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => pick_le q C i j) p.plus_high

lemma unpicked : vol (positive C - pick q C) ≤ 30000*e*q := by
  have h : nn (positive C - pick q C) := fun i j => sub_nonneg.mpr (pick_le _ _ _ _)
  unfold vol
  simp_rw [h.size_eq,row_sub,sum_sub_distrib]
  change wt (positive C) - wt (pick q C) ≤ _
  linarith only [p.keep_low,p.plus_high]

lemma total_error : vol (rot C (R C) - (pick q C - tp (pick q C))) ≤ 60000*e*q := by
  let A := positive C - pick q C
  have he : rot C (R C) - (pick q C - tp (pick q C)) = A - tp A := by
    funext i j
    simp only [A,Pi.sub_apply,tp,positive,plus]
    rw [skew C _ j i]
    omega
  rw [he]
  have h := vol_sub A (tp A)
  rw [vol_flip] at h
  have ht : vol A ≤ 30000*e*q := p.unpicked
  linarith only [h,ht]

end Near

end Lift

end
end HMY
