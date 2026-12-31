module

public import HMY.LiftColumn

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

def oneLoop (A : Board X X) (s : X) : Board X X := fun i => if i=s then insert s (A s) else A i

lemma loop_here (A : Board X X) (s : X) : oneLoop A s s = insert s (A s) := by simp [oneLoop]
lemma loop_else (A : Board X X) (h : i ≠ s) : oneLoop A s i = A i := by simp [oneLoop,h]

lemma only_loop (g : Plain A) (s i : X) : i ∈ oneLoop A s i ↔ i=s := by
  by_cases h : i=s
  · subst i; simp [loop_here]
  simp [loop_else A h,g.diag,h]

lemma loop_sym (g : Plain A) (s : X) : dual (oneLoop A s) = oneLoop A s := by
  apply sym_of_mem
  intro j i h
  by_cases hi : i=s
  · subst i
    rw [loop_here,mem_insert] at h
    by_cases hj : j=s
    · subst j; simp [loop_here]
    rw [loop_else A hj]
    exact g.flip (h.resolve_left hj)
  by_cases hj : j=s
  · subst j
    rw [loop_here]
    rw [loop_else A hi] at h
    exact mem_insert_of_mem (g.flip h)
  rw [loop_else A hi] at h
  rw [loop_else A hj]
  exact g.flip h

lemma R_else (A : Board X X) (hi : i ≠ s) (hj : j ≠ s) :
    R (oneLoop A s) i j = R A i j := by
  simp only [R,loop_else A hi,loop_else A hj]

def incR (A : Board X X) (s i : X) := R (oneLoop A s) s i - R A s i

lemma incR_range (A : Board X X) (s i : X) : 0 ≤ incR A s i ∧ incR A s i ≤ ind (A i) s := by
  by_cases hi : i = s
  · subst i; simp [incR,ind_nn]
  have h := card_le_card (inter_subset_inter (subset_insert s (A s)) (Subset.refl (A i)))
  have hi' : insert s (A s) ∩ A i ⊆ insert s (A s ∩ A i) := by
    intro t ht
    obtain ⟨hm,ht⟩ := mem_inter.mp ht
    rcases mem_insert.mp hm with rfl|he
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨he,ht⟩)
  unfold incR R
  rw [loop_here,loop_else A hi,ite_eq_right (Ne.symm hi),ite_eq_right (Ne.symm hi)]
  by_cases ht : s ∈ A i
  · rw [ind,ite_eq_left ht]
    have := (card_le_card hi').trans (card_insert_le _ _)
    omega
  have hh : insert s (A s) ∩ A i = A s ∩ A i := by
    ext t
    simp only [mem_inter,mem_insert]
    grind
  rw [hh,sub_self]
  exact ⟨le_rfl,ind_nn _ _⟩

lemma incR_few (g : Plain A) (s : X) :
    ∑ i, incR A s i ≤ (#(A s):ℤ) := by
  rw [← sum_ind]
  apply sum_le_sum
  intro i _
  have h := (incR_range A s i).2
  simp only [ind,sym_mem g.sym (i:=s) (j:=i)] at h
  exact h

lemma incR_sum (A : Board X X) (s : X) : ∑ i, incR A s i =
    errors (oneLoop A s) s - errors A s := by simp [errors,incR,sum_sub_distrib]

lemma incR_other (A : Board X X) (hi : i ≠ s) :
    errors (oneLoop A s) i = errors A i + incR A s i := by
  have ht : errors (oneLoop A s) i - errors A i = incR A s i := by
    rw [errors,errors,← sum_sub_distrib]
    rw [sum_eq_single s]
    · rw [flip_R _ i s,flip_R A i s]; rfl
    · intro t _ ht
      rw [R_else A hi ht,sub_self]
    · simp
  omega

lemma incR_total (A : Board X X) (s i : X) :
    errors (oneLoop A s) i = errors A i + incR A s i +
      (if i=s then ∑ t, incR A s t else 0) := by
  by_cases h : i=s
  · subst i
    rw [ite_eq_left rfl,incR_sum]
    simp [incR]
  rw [ite_eq_right h,add_zero,incR_other A h]


lemma new_repeats (A : Board X X) (s : X) : (#(repeated (oneLoop A s)):ℤ) ≤
    (#(repeated A):ℤ) + errors (oneLoop A s) s + 1 := by
  let S := univ.filter fun i => 0 < R (oneLoop A s) s i
  have ht : repeated (oneLoop A s) ⊆ insert s (repeated A ∪ S) := by
    intro i hi
    by_cases h : i=s
    · subst i; exact mem_insert_self _ _
    apply mem_insert_of_mem
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    by_cases he : j=s
    · subst j
      rw [flip_R] at hj
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    rw [R_else _ h he] at hj
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,j,hj⟩)
  have hs := cost_of_set (s := S) (a := 1) (R_nn (oneLoop A s) s)
    (fun i hi => by have := (mem_filter.mp hi).2; omega)
  have := (card_le_card ht).trans (card_insert_le _ _)
  have := card_union_le (repeated A) S
  rw [← errors] at hs
  omega

lemma repeats_total (g : Plain A) :
    2*(#(repeated A):ℤ) + 2*(∑ i, errors A i) ≤ (#(squares A):ℤ) := by
  let v := fun i j => R A i j^2-R A i j
  have hv (i j : X) : 0 ≤ v i j := by
    have h := int_linear_sq (R A i j)
    rw [abs_of_nonneg (R_nn _ _ _)] at h
    unfold v; omega
  have hh (i : X) (hi : i ∈ repeated A) : 2 ≤ ∑ j, v i j := by
    obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
    apply le_trans _ (single_le_sum (f:=v i) (fun t _ => hv i t) (mem_univ t))
    unfold v
    nlinarith
  have he := cost_of_set (s := repeated A) (a := 2)
    (w:=fun i => ∑ j, v i j) (fun i => sum_nonneg fun j _ => hv i j) hh
  unfold v at he
  simp only [sum_sub_distrib] at he
  rw [R_total g]
  unfold errors
  omega

lemma total_def (A : Board X X) : ∑ i, (2 - errors A i) =
    2*(Fintype.card X:ℤ) - ∑ i, errors A i := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_comm]
lemma total_slots (A : Board X X) : ∑ i, slots A i =
    (∑ i, (2-errors A i)) + ∑ i, max (errors A i - 2) 0 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold slots; omega

end Lift

end
end HMY
