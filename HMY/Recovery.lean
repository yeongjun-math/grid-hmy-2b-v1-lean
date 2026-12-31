module

public import HMY.SplitBound

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma common_simple (g : Simple G) (b : Simple B) : Simple (commonBoard G B) := by
  refine ⟨sym_of_mem ?_,fun i h => g.diag i (mem_inter.mp h).1,g.free.sub (fun _ => inter_subset_left)⟩
  intro i j h
  exact mem_inter.mpr ⟨g.flip (mem_inter.mp h).1,b.flip (mem_inter.mp h).2⟩

lemma Tight.simple_rich (a : Tight q h G B) {x y : X} (hne : x ≠ y) (hn : y ∉ G x) :
    q-10^16-5 ≤ HMY.paths G x y := by
  have l := a.l
  have he := a.many_paths (i:=x) (p:=y) (fun hp => hn (l.off hp hne.symm))
  have hd : (#(B y):ℤ) ≤ (#(G y):ℤ) + 1 := by
    apply le_trans (b:=(#(insert y (G y)):ℤ))
    · apply Int.ofNat_le.mpr
      apply card_le_card
      intro z hz
      by_cases h : z = y
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (l.off hz h)
    · exact_mod_cast card_insert_le y (G y)
  have hr : (#(miss G x ∩ G y):ℤ) ≤ (#(miss B x ∩ B y):ℤ) + #(B x ∩ B y) := by
    apply cover_card
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    by_cases hz : z ∈ miss B x
    · exact Or.inl (mem_inter.mpr ⟨hz,l.en y h₂⟩)
    right
    refine mem_inter.mpr ⟨?_,l.en y h₂⟩
    have hx := mem_miss.mp h₁
    have hf : B x ∩ B z ≠ ∅ := fun he => hz (mem_miss.mpr ⟨hx.1,he⟩)
    obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp hf
    obtain ⟨hpx,hpz⟩ := mem_inter.mp hp
    by_cases h : p=x
    · exact (sym_mem l.sym).mp (h ▸ hpz)
    by_cases h' : p=z
    · exact h' ▸ hpx
    exact False.elim (disj_at hx.2 (l.off hpx h) (l.off hpz h'))
  rw [paths_eq l.free (show y ∉ B x from fun hp => hn (l.off hp hne.symm)),l.sym,sym_r l.sym] at he
  rw [paths_eq l.simple.free hn,l.simple.sym,sym_r l.simple.sym]
  have := l.free x y hne
  omega

/-- Cutting edges of just one star can expose at most two further missing
pairs towards a nonedge from any other point. -/
lemma cut_star_r (b : Simple B) (a : Simple A) (en : Enlarge A B) {i x y : X}
    (old : Enlarge (mute B i) A) (hi : x ≠ i) (hn : y ∉ B x) :
    r A x y ≤ r B x y + 2 := by
  let D := if y=i then ∅ else B i ∩ B y
  have hd : #D ≤ 1 := by
    unfold D
    split
    · simp
    next h => exact b.free i y (Ne.symm h)
  have hr : (#(miss A x ∩ A y):ℤ) ≤ (#(miss B x ∩ B y):ℤ) + #(insert i D) := by
    apply cover_card
    intro z hz
    obtain ⟨hm,hz⟩ := mem_inter.mp hz
    by_cases he : z ∈ miss B x
    · exact Or.inl (mem_inter.mpr ⟨he,en _ hz⟩)
    right
    by_cases hzi : z=i
    · exact mem_insert.mpr (Or.inl hzi)
    have hx := mem_miss.mp hm
    have hf : B x ∩ B z ≠ ∅ := fun hv => he (mem_miss.mpr ⟨hx.1,hv⟩)
    obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp hf
    obtain ⟨hpx,hpz⟩ := mem_inter.mp hp
    have hpi : p=i := by
      by_contra h
      exact disj_at hx.2 (old _ (mem_mute.mpr ⟨hpx,hi,h⟩)) (old _ (mem_mute.mpr ⟨hpz,hzi,h⟩))
    subst p
    have hyi : y ≠ i := fun e => hn (e.symm ▸ hpx)
    refine mem_insert_of_mem ?_
    rw [show D=B i ∩ B y from ite_eq_right hyi]
    exact mem_inter.mpr ⟨b.flip hpz,en _ hz⟩
  rw [sym_r a.sym,sym_r b.sym]
  have := card_insert_le i D
  omega

lemma deg_loss (en : Enlarge A B) (i : X) :
    (#(B i):ℤ) ≤ (#(A i):ℤ) + (marks B - marks A) := by
  have he : (#(B i):ℤ) - #(A i) ≤ ∑ x, ((#(B x):ℤ) - #(A x)) :=
    single_le_sum (fun x _ => sub_nonneg.mpr (Int.ofNat_le.mpr (card_le_card (en x)))) (mem_univ i)
  rw [sum_sub_distrib,← marks,← marks] at he
  omega


end
end HMY
