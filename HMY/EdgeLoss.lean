module

public import HMY.Restore

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {Q : Board X X} {C T : Finset X} {x y z : X} {s : ℤ}

def removed (Q A : Board X X) : Board X X := fun i => Q i \ A i
@[simp] lemma mem_removed : y ∈ removed Q A x ↔ y ∈ Q x ∧ y ∉ A x := mem_sdiff

lemma remove_en (Q A : Board X X) : Enlarge (removed Q A) Q := fun _ => sdiff_subset
lemma removed_count (en : Enlarge A Q) : marks (removed Q A) = marks Q - marks A := by
  have he : sheet (removed Q A) = sheet Q \ sheet A := by ext z; simp
  have := marks_diff Q A
  rw [loss_enlarge en,sub_zero,loss] at this
  rw [← sheet_card,he,this]

lemma degree_rest (en : Enlarge A Q) (he : ClosedIn Q A T) (g : Simple Q)
    (a : Simple A) (x : X) :
    touch Q T x = touch A T x + (#(removed Q A x):ℤ) := by
  have hs : A x ∩ T ⊆ Q x ∩ T := inter_subset_inter (en _) (Subset.refl _)
  have hf : (Q x ∩ T) \ (A x ∩ T) = removed Q A x := by
    ext y
    simp only [mem_sdiff,mem_inter,mem_removed]
    refine ⟨fun h => ⟨h.1.1,fun h' => h.2 ⟨h',h.1.2⟩⟩,
      fun h => ⟨⟨h.1,(he.both g a h.1 h.2).2⟩,fun h' => h.2 h'.1⟩⟩
  have ht := card_sdiff_add_card_eq_card hs
  rw [hf] at ht
  unfold touch
  omega

lemma removed_simple (g : Simple Q) (a : Simple A) : Simple (removed Q A) := by
  refine ⟨sym_of_mem ?_,fun i h => g.diag i (remove_en _ _ i h),g.free.sub (remove_en _ _)⟩
  intro i j h
  rw [mem_removed] at h ⊢
  exact ⟨g.flip h.1,fun he => h.2 (a.flip he)⟩

lemma cut_mass {D : Board X X} (d : Simple D) (C : Finset X)
    (hc : ∀ i j, j ∈ D i → i ∈ C ∨ j ∈ C) :
    2*(∑ i ∈ univ \ C, (#(D i):ℤ)) ≤ marks D := by
  have he : ∑ i ∈ univ \ C, (#(D i):ℤ) = incSum D (univ \ C) C := by
    apply sum_congr rfl
    intro i hi
    have hs : D i ⊆ C := fun j hj => (hc i j hj).resolve_left (mem_sdiff.mp hi).2
    rw [touch,inter_eq_left.mpr hs]
  have hl : incSum D C (univ \ C) ≤ ∑ i ∈ C, (#(D i):ℤ) :=
    sum_le_sum fun _ _ => Int.ofNat_le.mpr (card_le_card inter_subset_left)
  have ht := sum_sdiff (f:=fun i => (#(D i):ℤ)) (subset_univ C)
  rw [inc_swap d.sym] at he
  unfold marks
  omega

lemma intact (u : Attachment Q A T s) (C : Finset X)
    (hc : ∀ i j, j ∈ Q i → j ∉ A i → i ∈ C ∨ j ∈ C) :
    ∃ U ⊆ T, s-(#C:ℤ) ≤ (#U:ℤ) ∧ toll Q U = toll A U := by
  let D := removed Q A
  let F := (univ \ C).filter fun i => (D i).Nonempty
  have hd : 2*(∑ i ∈ univ \ C, (#(D i):ℤ)) ≤ marks D :=
    cut_mass (removed_simple u.g u.a) C (fun i j h =>
      hc i j (mem_removed.mp h).1 (mem_removed.mp h).2)
  have hl : (#F:ℤ) * 1 ≤ ∑ i ∈ univ \ C, (#(D i):ℤ) := by
    apply le_trans _ (weight_mono (w:=fun i => (#(D i):ℤ)) (fun _ => Int.natCast_nonneg _)
      (show F ⊆ univ \ C from filter_subset _ _))
    apply isum_lo
    intro i hi
    exact Int.ofNat_le.mpr (card_pos.mpr (mem_filter.mp hi).2)
  have he : marks D = 2*((#T:ℤ)-s) := (removed_count u.en).trans u.balance
  let U := T \ (C ∪ F)
  refine ⟨U,sdiff_subset,?_,?_⟩
  · have := cut_bound T (C ∪ F)
    have := card_union_le C F
    unfold U
    omega
  have hu (i : X) : Q i ∩ U = A i ∩ U := by
    apply Subset.antisymm _ (inter_subset_inter (u.en _) (Subset.refl _))
    intro j hj
    obtain ⟨hij,hj⟩ := mem_inter.mp hj
    refine mem_inter.mpr ⟨?_,hj⟩
    by_contra hn
    obtain ⟨_,hc'⟩ := mem_sdiff.mp hj
    have hy : i ∈ D j := mem_removed.mpr ⟨u.g.flip hij,fun h => hn (u.a.flip h)⟩
    have hf : j ∈ F := mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_univ _,fun h => hc' (mem_union_left _ h)⟩,i,hy⟩
    exact hc' (mem_union_right _ hf)
  simp only [toll,touch,hu]


end
end HMY
