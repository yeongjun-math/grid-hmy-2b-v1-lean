module

public import HMY.Dyadic
public import HMY.PolarPaths
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

open Sum

lemma transport_reg (e : X ≃ Y) (hf : Free B) (hs : dual B = B) (hr : Regular q B) :
    Free (transport e B) ∧ dual (transport e B) = transport e B ∧ Regular q (transport e B) := by
  have ht : dual (transport e B) = transport e B := by
    apply sym_of_mem
    intro i j h
    rw [mem_transport] at h ⊢
    exact (sym_mem hs).mp h
  have he (i : Y) : f q (transport e B) i = 0 := by
    rw [f,transport,card_image_of_injective _ e.injective]
    exact hr.1 (e.symm i)
  refine ⟨?_,ht,he,by rw [ht]; exact he⟩
  apply free_of_rect
  intro i j p x hij hpx hp hx hp' hx'
  simp only [mem_transport] at hp hx hp' hx'
  exact hpx (e.symm.injective (hf.rect
    (fun h => hij (e.symm.injective h)) hp hx hp' hx'))

def singletonBack (w : X) (_ : Fintype.card Y = 1) : Other w ⊕ Y → X
  | .inl i => i.val
  | .inr _ => w

lemma bij_single (w : X) (hc : Fintype.card Y = 1) :
    Function.Bijective (singletonBack w hc) := by
  obtain ⟨u,hu⟩ := Fintype.card_eq_one_iff.mp hc
  constructor
  · rintro (i|i) (j|j) h <;> simp only [singletonBack] at h
    · exact congrArg inl (Subtype.ext h)
    · exact False.elim (i.property h)
    · exact False.elim (j.property h.symm)
    · exact congrArg inr ((hu i).trans (hu j).symm)
  · intro i
    by_cases hi : i = w
    · exact ⟨inr u,hi.symm⟩
    · exact ⟨inl ⟨i,hi⟩,rfl⟩

lemma return_model {w : X} {A : Board (Other w) (Other w)}
    (g : Simple A) (sz : (Fintype.card X:ℤ) = q^2+q+1) (hc : Fintype.card Y = 1)
    {C : Board (Other w ⊕ Y) (Other w ⊕ Y)}
    (hf : Free C) (hs : dual C = C) (hr : Regular q C)
    (he : ∀ x y, y ∈ A x → inl y ∈ C (inl x)) :
    ∃ Q, Polar q Q ∧ Enlarge (liftOff w A) (mute Q w) := by
  let e := Equiv.ofBijective _ (bij_single w hc)
  obtain ⟨h₁,h₂,h₃⟩ := transport_reg e hf hs hr
  refine ⟨offDiag (transport e C),⟨sz,_,off_looped h₁ h₂,h₃⟩,?_⟩
  intro i j h
  obtain ⟨hi,hj,hij⟩ := lift_mem.mp h
  let x : Other w := ⟨i,hi⟩
  let y : Other w := ⟨j,hj⟩
  have hx : e.symm i = inl x := e.symm_apply_eq.mpr rfl
  have hy : e.symm j = inl y := e.symm_apply_eq.mpr rfl
  have hn : j ≠ i := fun h => g.ne hij (Subtype.ext h)
  refine mem_mute.mpr ⟨mem_offDiag.mpr ⟨hn,?_⟩,hi,hj⟩
  rw [mem_transport,hx,hy]
  exact he x y hij

lemma lift_loss (w : X) (A B : Board (Other w) (Other w)) :
    loss (liftOff w A) (liftOff w B) = loss A B := by
  have he : commonBoard (liftOff w A) (liftOff w B) = liftOff w (commonBoard A B) := by
    funext i
    ext j
    simp only [commonBoard,mem_inter,lift_mem]
    grind
  rw [← common_loss,he,lift_count,lift_count,common_loss]

lemma Polar.puncture_cap (p : Polar q G) (r : Arith q) (w : X) :
    marks (mute G w) ≤ target q - 2*q := by
  rw [mute_count p.simple]
  have := p.cap r
  have := p.min_deg w
  omega

lemma Polar.puncture_rich (p : Polar q G) {i j w : X} (hi : i ≠ w) (hj : j ≠ w)
    (hne : i ≠ j) (hn : j ∉ mute G w i) : q-3 ≤ paths (mute G w) i j := by
  have hn' : j ∉ G i := fun h => hn (mem_mute.mpr ⟨h,hi,hj⟩)
  have := cut_paths p.simple hi hj
  have := lost_start p.simple hn' w
  have := lost_end p.simple hn' w
  have := p.rich hne hn'
  omega

lemma Polar.puncture_recover (p : Polar q B) (g : Simple G) {w : X}
    (hw : G w = ∅) (hs : loss (mute B w) G < q-3) : Enlarge G (mute B w) := by
  intro i j hj
  have hi : i ≠ w := by intro h; subst i; simp [hw] at hj
  have hj' : j ≠ w := by intro h; subst j; have := g.flip hj; simp [hw] at this
  by_contra hn
  have h := charge_absent (p.simple.muted w).free g.free hj hn
  have := p.puncture_rich hi hj' (g.ne hj).symm hn
  omega

end
end HMY
