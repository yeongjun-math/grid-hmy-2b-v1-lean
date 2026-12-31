module

public import HMY.Graphs

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def arrows (i : X) (s : Finset X) : Finset (X × X) :=
  (s.image (fun x => (i,x))) ∪ (s.image (fun x => (x,i)))

@[simp] lemma mem_arrows {i j x : X} {s : Finset X} :
    (j,x) ∈ arrows i s ↔ (j=i ∧ x ∈ s) ∨ (x=i ∧ j ∈ s) := by
  simp [arrows, eq_comm, and_comm]

lemma arrows_card (i : X) (s : Finset X) (hi : i ∉ s) :
    (#(arrows i s) : ℤ) = 2*(#s : ℤ) := by
  unfold arrows
  have hd : Disjoint (s.image (fun x => (i,x))) (s.image (fun x => (x,i))) := by
    rw [Finset.disjoint_left]
    rintro ⟨j,x⟩ ha hb
    simp only [mem_image, Prod.mk.injEq] at ha hb
    obtain ⟨a,_,h,_⟩ := ha
    obtain ⟨b,hb,e,_⟩ := hb
    exact hi ((e.trans h.symm) ▸ hb)
  rw [card_union_of_disjoint hd, card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2),
    card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1)]
  omega

def alterStar (G : Board X X) (i : X) (E P : Finset X) : Board X X :=
  fun j => univ.filter fun x => (x ∈ G j ∧ (j,x) ∉ arrows i E) ∨ (j,x) ∈ arrows i P

lemma disj_at {s t : Finset X} (he : s ∩ t = ∅) {y : X} (hs : y ∈ s) (ht : y ∈ t) : False := by
  have hm := mem_inter.mpr ⟨hs,ht⟩
  rw [he] at hm
  exact notMem_empty _ hm

/-- Exchange at one vertex of the simple graph underneath a looped matrix. -/
lemma star_exchange (g : Simple G) (ex : Exchange G) (en : Enlarge G B)
    {i : X} {E P : Finset X} (hi : i ∉ P) (ho : ∀ p ∈ P, p ∉ G i)
    (hp : ∀ p ∈ P, ∀ x ∈ P, p ≠ x → B p ∩ B x = ∅)
    (hx : ∀ p ∈ P, ∀ x ∈ G i, x ∉ E → B p ∩ B x = ∅) :
    (#P : ℤ) ≤ 101*(#E : ℤ) := by
  let A := alterStar G i E P
  have mem (j x : X) : x ∈ A j ↔ (x ∈ G j ∧ (j,x) ∉ arrows i E) ∨ (j,x) ∈ arrows i P := by
    simp only [A, alterStar,mem_filter,mem_univ,true_and]
  have hs : dual A = A := by
    apply sym_of_mem
    intro x j h
    rw [mem] at h ⊢
    simp only [mem_arrows] at h ⊢
    rw [sym_mem g.sym (i := j) (j := x), or_comm (a := x=i ∧ j ∈ E),
      or_comm (a := x=i ∧ j ∈ P)]
    exact h
  have hd (j : X) : j ∉ A j := by
    simp only [mem,mem_arrows]
    rintro (⟨h,_⟩ | ⟨e,h⟩ | ⟨e,h⟩)
    · exact g.diag j h
    · exact hi (e ▸ h)
    · exact hi (e ▸ h)
  have old (j x : X) (hj : i ≠ j) (hx : x ≠ i) (h : x ∈ A j) : x ∈ G j := by
    rcases (mem j x).mp h with h|h
    · exact h.1
    · simp [hj.symm,hx] at h
  have hf : Free A := by
    apply free_extension g.free hs (fun j x => j=i ∧ x ∈ P)
    · intro j x h hn
      rcases (mem j x).mp h with h|h
      · exact False.elim (hn h.1)
      · exact mem_arrows.mp h
    · rintro a j p x ⟨ha,hp'⟩ hij hpx hix hjp hjx
      subst a
      have hpi : p ≠ i := fun e => hi (e ▸ hp')
      have hxi : x ≠ i := fun e => hd i (e ▸ hix)
      have h₁ := en p (g.flip (old j p hij hpi hjp))
      have h₂ := en x (g.flip (old j x hij hxi hjx))
      rcases (mem i x).mp hix with h|h
      · exact disj_at (hx p hp' x h.1 (fun hh => h.2 (mem_arrows.mpr (Or.inl ⟨rfl,hh⟩)))) h₁ h₂
      · have hx' : x ∈ P := by simpa [hxi] using h
        exact disj_at (hp p hp' x hx' hpx) h₁ h₂
  have he := ex A ⟨hs,hd,hf⟩
  have hg : arrows i P ⊆ sheet A \ sheet G := by
    rintro ⟨j,x⟩ h
    refine mem_sdiff.mpr ⟨mem_sheet.mpr ((mem j x).mpr (Or.inr h)),?_⟩
    intro hh
    have h' : x ∈ G j := mem_sheet.mp hh
    rcases mem_arrows.mp h with ⟨e,ha⟩|⟨e,ha⟩
    · subst j; exact ho x ha h'
    · subst x; exact ho j ha (g.flip h')
  have hl : sheet G \ sheet A ⊆ arrows i (E.erase i) := by
    rintro ⟨j,x⟩ h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    have h' : x ∈ G j := mem_sheet.mp h1
    have hm : (j,x) ∈ arrows i E := by
      by_contra hh
      exact h2 (mem_sheet.mpr ((mem j x).mpr (Or.inl ⟨h',hh⟩)))
    rw [mem_arrows] at hm ⊢
    rcases hm with ⟨e,h⟩|⟨e,h⟩
    · exact Or.inl ⟨e,mem_erase.mpr ⟨(g.ne h').trans_eq e,h⟩⟩
    · exact Or.inr ⟨e,mem_erase.mpr ⟨(g.ne (g.flip h')).trans_eq e,h⟩⟩
  have ha := arrows_card i P hi
  have hb := arrows_card i (E.erase i) (notMem_erase _ _)
  have := card_le_card hg
  have := card_le_card hl
  have := card_le_card (erase_subset i E)
  unfold loss at he
  omega

lemma Exchange.path (ex : Exchange G) (g : Simple G) {i p : X}
    (hne : i ≠ p) (hn : p ∉ G i) : 0 < paths G i p := by
  by_contra hh
  have hf := star_exchange g ex (show Enlarge G G from fun _ => Subset.refl _)
    (i := i) (E := ∅) (P := {p}) (by simpa) (by simpa)
    (by simp) (by
      intro z hz x hx _
      obtain rfl := mem_singleton.mp hz
      by_contra ha
      obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp ha
      exact hh (has_path.mpr ⟨x,y,hx,g.flip (mem_inter.mp hy).2,g.flip (mem_inter.mp hy).1⟩))
  simp at hf


end
end HMY
