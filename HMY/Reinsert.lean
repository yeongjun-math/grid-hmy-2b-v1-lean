module

public import HMY.ColorCycles

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {Q : Board X X} {w b : X} {T : Finset X} {c : X → X}

/-- A triangle permits us to omit one identification. -/
lemma merge_with_saving {F : Finset (X × X)}
    (hs : ∀ i j, (i,j) ∈ F → (j,i) ∈ F) (T : Finset X) (c : X → X)
    (k : ℤ) (hk : k=0 ∨ (k=1 ∧ triangleIn F)) :
    ∃ d : X → X, (∀ i j, c i = c j → d i = d j) ∧
    (∀ i j, (i,j) ∈ F → d i = d j) ∧
    2*(#(T.image c):ℤ)+2*k ≤ (#F:ℤ)+2*(#(T.image d):ℤ) := by
  rcases hk with rfl|⟨rfl,x,y,z,hxy,hxz,hyz,h1,h2,h3⟩
  · obtain ⟨d,hd,he,hu⟩ := merge_colors F hs T c
    have hh : #(discord F c) ≤ #F := card_le_card (filter_subset _ _)
    exact ⟨d,hd,he,by omega⟩
  let E := (F.erase (x,y)).erase (y,x)
  have em (i j : X) : (i,j) ∈ E ↔ (i,j) ∈ F ∧ (i ≠ x ∨ j ≠ y) ∧ (i ≠ y ∨ j ≠ x) := by
    simp only [E,mem_erase,ne_eq,Prod.mk.injEq]
    grind
  have he (i j : X) (h : (i,j) ∈ E) : (j,i) ∈ E := by
    rw [em] at h ⊢
    exact ⟨hs _ _ h.1,h.2.2.symm,h.2.1.symm⟩
  obtain ⟨d,hd,hh,hu⟩ := merge_colors E he T c
  have hxz' := hh x z ((em _ _).mpr ⟨h2,Or.inr hyz.symm,Or.inl hxy⟩)
  have hyz' := hh y z ((em _ _).mpr ⟨h3,Or.inl hxy.symm,Or.inr hxz.symm⟩)
  refine ⟨d,hd,?_,?_⟩
  · intro i j h
    by_cases h1 : i=x ∧ j=y
    · rw [h1.1,h1.2,hxz',hyz']
    by_cases h2 : i=y ∧ j=x
    · rw [h2.1,h2.2,hxz',hyz']
    exact hh _ _ ((em _ _).mpr ⟨h,by grind⟩)
  · have he' : #(discord E c) ≤ #E := card_le_card (filter_subset _ _)
    have hn : (y,x) ≠ (x,y) := fun e => hxy (Prod.mk.inj e).2
    have := card_erase_add_one h1
    have hE : #E + 1 = #(F.erase (x,y)) := card_erase_add_one (mem_erase.mpr ⟨hn,hs _ _ h1⟩)
    omega

lemma return_colors (g : Simple G) (p : Polar q Q) (en : Enlarge (mute G w) (mute Q w))
    (k : ℤ) (hk : k=0 ∨ (k=1 ∧ triangleIn (delEdges Q (mute G w) w))) :
    ∃ c, ReturnColors q Q (mute G w) w (G w) c ∧
      marks G - marks (mute Q w) + 2*k ≤ 2*(#((G w).image c):ℤ) := by
  let A := mute G w
  let T := G w
  let F := delEdges Q A w
  have a := g.muted w
  have m := p.simple.muted w
  have hs (i j : X) (h : (i,j) ∈ F) : (j,i) ∈ F := by
    obtain ⟨hh,hn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_sheet.mpr (m.flip (mem_sheet.mp hh)),
      fun he => hn (mem_sheet.mpr (a.flip (mem_sheet.mp he)))⟩
  have ht := one_touch g w
  obtain ⟨c,hc,hc'⟩ := initial_colors ht
  obtain ⟨d,hd,he,hu⟩ := merge_with_saving hs T c k hk
  have hd' : Coherent A T d := fun x hx y hy h => hd x y (hc x hx y hy h)
  refine ⟨d,⟨p,a,en,g.diag w,ht,hd',he⟩,?_⟩
  have hl : (#F:ℤ) = loss (mute Q w) (mute G w) := rfl
  have hh := marks_diff (mute G w) (mute Q w)
  rw [loss_enlarge en,mute_count g] at hh
  unfold T at hu
  rw [hc'] at hu
  omega

/-- A point removed from a polarity graph is forced back into its original
neighborhood as soon as the signed gain reaches three (four for a nonabsolute point). -/
theorem reinsert (g : Simple G) (p : PlaneData q Q B) (en : Enlarge (mute G w) (mute Q w))
    (hm : marks Q - 2*q + 6 ≤ marks G) : Enlarge G Q := by
  have ht : G w ⊆ Q w := by
    intro b hb
    by_contra ho
    obtain ⟨c,r,hc⟩ := return_colors g p.polar en 0 (Or.inl rfl)
    have hu := mute_count p.l.simple w
    have hd := p.degree_point w
    by_cases hw : w ∈ loops B
    · have := r.root_absolute p hw hb ho
      rw [ite_eq_left hw] at hd
      omega
    rw [ite_eq_right hw] at hd
    have he := r.cycle_forced hb ho (by omega)
    obtain ⟨d,s,hs⟩ := return_colors g p.polar en 1 (Or.inr ⟨rfl,he⟩)
    have := s.no_five hb ho
    omega
  intro i j hj
  by_cases hi : i = w
  · subst i; exact ht hj
  by_cases hx : j = w
  · subst j; exact p.l.simple.flip (ht (g.flip hj))
  exact (mem_mute.mp (en i (mem_mute.mpr ⟨hj,hi,hx⟩))).1

end
end HMY
