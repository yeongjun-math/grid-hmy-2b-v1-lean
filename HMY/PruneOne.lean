module

public import HMY.SquareCount

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {w i j k l : X}

def dropEdge (G : Board X X) (i j : X) : Board X X := fun x =>
  (G x).filter fun y => (x,y) ∉ arrows i {j}

@[simp] lemma mem_dropEdge {x y : X} : y ∈ dropEdge G i j x ↔
    y ∈ G x ∧ ¬((x=i ∧ y=j) ∨ (y=i ∧ x=j)) := by
  simp only [dropEdge,mem_filter,mem_arrows,mem_singleton]

lemma drop_en (G : Board X X) (i j : X) : Enlarge (dropEdge G i j) G := fun _ => filter_subset _ _

lemma drop_plain (g : Plain G) (i j : X) : Plain (dropEdge G i j) := by
  refine ⟨sym_of_mem ?_,fun x h => g.diag _ (drop_en _ _ _ x h)⟩
  intro x y h
  rw [mem_dropEdge] at h ⊢
  exact ⟨g.flip h.1,fun e => h.2 e.symm⟩

lemma drop_loss (G : Board X X) (hne : i ≠ j) : loss G (dropEdge G i j) ≤ 2 := by
  have hs : sheet G \ sheet (dropEdge G i j) ⊆ arrows i {j} := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h
    by_contra hh
    exact hn (mem_sheet.mpr (mem_filter.mpr ⟨mem_sheet.mp hx,hh⟩))
  have := card_le_card hs
  have h := arrows_card i {j} (by simpa using hne)
  rw [card_singleton] at h
  unfold loss
  omega

lemma drop_better (g : Plain G) (h : around G i j k l) :
    copies (dropEdge G i j) < copies G := by
  have ht : #(squares (dropEdge G i j)) < #(squares G) := by
    apply card_lt_card
    refine ⟨square_sub (drop_en _ _ _),fun hh => ?_⟩
    have he := (in_squares.mp (hh (in_squares.mpr h))).1
    exact (mem_dropEdge.mp he).2 (Or.inl ⟨rfl,rfl⟩)
  have := full_count g
  have := full_count (drop_plain g i j)
  omega

lemma avoid_star (g : Plain G) (w : X) (hn : squares G ≠ ∅) :
    ∃ i j k l, around G i j k l ∧ i ≠ w ∧ j ≠ w := by
  obtain ⟨⟨i,j,k,l⟩,h⟩ := ne_empty_iff_nonempty.mp hn
  have hh := in_squares.mp h
  obtain ⟨a,b,_,_,e,f⟩ := in_squares.mp h
  by_cases hi : i=w
  · subst i; exact ⟨_,_,_,_,hh.turn,g.ne a,e.symm⟩
  by_cases hj : j=w
  · subst j; exact ⟨_,_,_,_,hh.turn.turn,g.ne b,f.symm⟩
  exact ⟨_,_,_,_,hh,hi,hj⟩

/-- Keep any prescribed star, deleting at most one undirected edge per
four-cycle. Each step destroys a whole orbit of ordered four-tuples. -/
theorem prune_at {G : Board X X} (g : Plain G) (w : X) :
    ∃ K, Simple K ∧ Enlarge K G ∧ K w=G w ∧ loss G K ≤ 2*(copies G:ℤ) := by
  by_cases hn : squares G = ∅
  · exact ⟨G,⟨g.sym,g.diag,(empty_squares g).mp hn⟩,fun _ => Subset.refl _,rfl,
      by rw [loss_self]; omega⟩
  obtain ⟨i,j,k,l,h,hi,hj⟩ := avoid_star g w hn
  have hd := drop_better g h
  obtain ⟨K,a,en,hw,hl⟩ := prune_at (drop_plain g i j) w
  refine ⟨K,a,en.trans (drop_en _ _ _),?_,?_⟩
  · rw [hw]
    ext y
    simp [hi.symm,hj.symm]
  · have := loss_tri G (dropEdge G i j) K
    have := drop_loss G (g.ne h.1).symm
    omega
termination_by copies G
decreasing_by exact hd


end
end HMY
