module

public import HMY.Colors

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {Q : Board X X} {w b x y z : X} {T : Finset X} {c : X → X}

/-- A coloring after all deleted edges away from a fixed point have
identified their endpoints. No restriction on deletions outside T is needed. -/
structure ReturnColors (q : ℤ) (Q A : Board X X) (w : X) (T : Finset X) (c : X → X) : Prop where
  p : Polar q Q
  a : Simple A
  en : Enlarge A (mute Q w)
  own : w ∉ T
  once : uniqueTouch A T
  coherent : Coherent A T c
  join : ∀ i j, (i,j) ∈ sheet (mute Q w) \ sheet A → c i = c j

namespace ReturnColors
variable (r : ReturnColors q Q A w T c)
include r

lemma outside (hx : x ∈ T) : x ≠ w := fun e => r.own (e ▸ hx)

lemma stay (hx : x ≠ w) (hy : y ≠ w) (h : y ∈ Q x) (hn : y ∉ A x) :
    c x = c y :=
  r.join x y (mem_sdiff.mpr ⟨mem_sheet.mpr (mem_mute.mpr ⟨h,hx,hy⟩),
    fun he => hn (mem_sheet.mp he)⟩)

lemma force_middle (hx : x ∈ T) (hy : y ∈ T) (hn : c x ≠ c y)
    (hz : z ≠ w) (ha : z ∈ Q x) (hb : z ∈ Q y) :
    z ∈ T ∧ ((z ∈ A x ∧ c z = c y) ∨ (z ∈ A y ∧ c z = c x)) := by
  have a : z ∈ A x ∨ c z = c x :=
    or_iff_not_imp_left.mpr fun h => (r.stay (r.outside hx) hz ha h).symm
  have b : z ∈ A y ∨ c z = c y :=
    or_iff_not_imp_left.mpr fun h => (r.stay (r.outside hy) hz hb h).symm
  have ht : z ∈ T := by
    by_contra hh
    have ax : c z = c x := a.elim (fun h => r.coherent z hh x (r.a.flip h) hx) id
    have ay : c z = c y := b.elim (fun h => r.coherent z hh y (r.a.flip h) hy) id
    exact hn (ax.symm.trans ay)
  refine ⟨ht,?_⟩
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim (hn (congrArg c (r.once z x y (r.a.flip a) hx (r.a.flip b) hy)))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact False.elim (hn (a.symm.trans b))

lemma bridge (hb : b ∈ T) (ho : b ∉ Q w) (hx : x ∈ T) (hn : c b ≠ c x) :
    Looks A T c b x ∨ ∃ z ∈ A x ∩ T, z ∈ Q b ∧ c z = c b := by
  by_cases he : x ∈ Q b
  · have hv : x ∈ A b := by
      by_contra h
      exact hn (r.stay (r.outside hb) (r.outside hx) he h)
    exact Or.inl ⟨x,mem_inter.mpr ⟨hv,hx⟩,rfl⟩
  obtain ⟨z,hz⟩ := r.p.diameter (fun e => hn (congrArg c e)) he
  obtain ⟨ha,hc⟩ := mem_inter.mp hz
  have hw : z ≠ w := fun e => ho (r.p.simple.flip (e ▸ ha))
  obtain ⟨ht,h⟩ := r.force_middle hb hx hn hw ha hc
  rcases h with h|h
  · exact Or.inl ⟨z,mem_inter.mpr ⟨h.1,ht⟩,h.2⟩
  · exact Or.inr ⟨z,mem_inter.mpr ⟨h.1,ht⟩,ha,h.2⟩

lemma looks (hb : b ∈ T) (ho : b ∉ Q w) (hx : x ∈ T) (hn : c b ≠ c x) :
    Looks A T c b x ∨ Looks A T c x b := by
  rcases r.bridge hb ho hx hn with h|⟨z,hz,_,hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨z,hz,hc⟩

lemma same_look (h₁ : Looks A T c x y) (h₂ : Looks A T c x z) : c y = c z := by
  obtain ⟨u,hu,eu⟩ := h₁
  obtain ⟨v,hv,ev⟩ := h₂
  have he := r.once x u v (mem_inter.mp hu).1 (mem_inter.mp hu).2
    (mem_inter.mp hv).1 (mem_inter.mp hv).2
  exact eu.symm.trans ((congrArg c he).trans ev)

lemma third (hb : b ∈ T) (ho : b ∉ Q w) (hx : x ∈ T)
    (hxy : c x ≠ c y) (hbx : c b ≠ c x) (hby : c b ≠ c y) (hl : Looks A T c x y) : False := by
  obtain ⟨u,hu,he⟩ := hl
  obtain ⟨ha,ht⟩ := mem_inter.mp hu
  have hxu : Looks A T c x u := ⟨u,mem_inter.mpr ⟨ha,ht⟩,rfl⟩
  have hux : Looks A T c u x := ⟨x,mem_inter.mpr ⟨r.a.flip ha,hx⟩,rfl⟩
  have hbu : c b ≠ c u := fun e => hby (e.trans he)
  have hx' := (r.looks hb ho hx hbx).resolve_right (fun h => hbu (r.same_look h hxu))
  have hu' := (r.looks hb ho ht hbu).resolve_right (fun h => hbx (r.same_look h hux))
  exact hxy ((r.same_look hx' hu').trans he)

lemma monochrome (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (hx : x ∈ T) (hx' : x ∉ Q w) : c b = c x := by
  by_contra hn
  have hu : T.image c ⊆ {c b, c x} := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    by_contra he
    simp only [mem_insert,mem_singleton,not_or] at he
    rcases r.looks hb ho hy (Ne.symm he.1) with h|h
    · exact r.third hx hx' hb (Ne.symm he.1) (Ne.symm hn) (Ne.symm he.2) h
    · exact r.third hx hx' hy he.1 (Ne.symm he.2) (Ne.symm hn) h
  have := card_le_card hu
  have := card_insert_le (c b) {c x}
  rw [card_singleton] at this
  omega

lemma no_third_point (hx : x ∈ T) (hy : y ∈ T) (hne : c x ≠ c y) (hxy : y ∈ A x)
    (hz : z ≠ w) (ha : z ∈ Q x) (hb : z ∈ Q y) : False := by
  obtain ⟨ht,h⟩ := r.force_middle hx hy hne hz ha hb
  rcases h with h|h
  · exact r.p.simple.ne hb (r.once x z y h.1 ht hxy hy)
  · exact r.p.simple.ne ha (r.once y z x h.1 ht (r.a.flip hxy) hx)

end ReturnColors

end
end HMY
