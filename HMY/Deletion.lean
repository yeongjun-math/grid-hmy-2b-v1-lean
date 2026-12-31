module

public import HMY.Polarity

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- Isolate w, retaining the ambient labels. -/
def mute (G : Board X X) (w : X) : Board X X :=
  fun i => (G i).filter fun j => i ≠ w ∧ j ≠ w
@[simp] lemma mem_mute {w i j : X} :
    j ∈ mute G w i ↔ j ∈ G i ∧ i ≠ w ∧ j ≠ w := mem_filter

lemma mute_en (G : Board X X) (w : X) : Enlarge (mute G w) G := fun _ => filter_subset _ _
@[simp] lemma mute_self (G : Board X X) (w : X) : mute G w w = ∅ := by simp [mute]
lemma mute_ne (G : Board X X) {w i : X} (h : i ≠ w) : mute G w i = (G i).erase w := by
  ext j
  simp [h,and_comm]

lemma Simple.muted (g : Simple G) (w : X) : Simple (mute G w) := by
  refine ⟨?_,fun i h => g.diag _ ((mute_en _ _ i) h),g.free.sub (mute_en _ _)⟩
  apply sym_of_mem
  intro i j h
  rw [mem_mute] at h ⊢
  exact ⟨g.flip h.1,h.2.symm⟩

lemma mute_count (g : Simple G) (w : X) : marks (mute G w) = marks G - 2*(#(G w) : ℤ) := by
  have he : sheet G \ sheet (mute G w) = arrows w (G w) := by
    ext ⟨i,j⟩
    simp only [mem_sdiff,mem_sheet,mem_mute,mem_arrows]
    constructor
    · rintro ⟨h,hn⟩
      by_cases hi : i = w
      · subst i; exact Or.inl ⟨rfl,h⟩
      · have hj : j = w := by by_contra hh; exact hn ⟨h,hi,hh⟩
        subst j
        exact Or.inr ⟨rfl,g.flip h⟩
    · rintro (⟨e,h⟩|⟨e,h⟩)
      · subst i; simp [h]
      · subst j; simp [g.flip h]
  have hm := marks_diff G (mute G w)
  rw [loss_enlarge (mute_en _ _),loss,he,arrows_card _ _ (g.diag w)] at hm
  omega

abbrev Other {X : Type} (w : X) := {x : X // x ≠ w}

def away (G : Board X X) (w : X) : Board (Other w) (Other w) :=
  fun i => univ.filter fun j => j.val ∈ G i.val

def liftOff (w : X) (A : Board (Other w) (Other w)) : Board X X :=
  fun i => if hi : i ≠ w then (A ⟨i,hi⟩).image Subtype.val else ∅

lemma lift_mem {w : X} {A : Board (Other w) (Other w)} {i j : X} :
    j ∈ liftOff w A i ↔ ∃ hi : i ≠ w, ∃ hj : j ≠ w,
      (⟨j,hj⟩ : Other w) ∈ A ⟨i,hi⟩ := by
  constructor
  · intro h
    unfold liftOff at h
    split at h
    next hi =>
      obtain ⟨⟨x,hx⟩,hx',he⟩ := mem_image.mp h
      change x=j at he
      subst j
      exact ⟨hi,hx,hx'⟩
    next => exact False.elim (notMem_empty _ h)
  · rintro ⟨hi,hj,h⟩
    unfold liftOff
    rw [dite_eq_left hi]
    exact mem_image_of_mem _ h

@[simp] lemma lift_old {w : X} {A : Board (Other w) (Other w)} {i j : Other w} :
    j.val ∈ liftOff w A i.val ↔ j ∈ A i := by
  rw [lift_mem]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨i.property,j.property,h⟩⟩

@[simp] lemma lift_self (w : X) (A : Board (Other w) (Other w)) : liftOff w A w = ∅ := by
  simp [liftOff]

@[simp] lemma away_mem {w : X} {i j : Other w} : j ∈ away G w i ↔ j.val ∈ G i.val := by
  simp [away]

lemma lift_away (G : Board X X) (w : X) : liftOff w (away G w) = mute G w := by
  funext i
  ext j
  rw [lift_mem,mem_mute]
  exact ⟨fun ⟨a,b,h⟩ => ⟨away_mem.mp h,a,b⟩,fun h => ⟨h.2.1,h.2.2,away_mem.mpr h.1⟩⟩

lemma lift_count (w : X) (A : Board (Other w) (Other w)) : marks (liftOff w A) = marks A := by
  let z := fun p : Other w × Other w => (p.1.val,p.2.val)
  have hi : Function.Injective z := by
    rintro ⟨i,j⟩ ⟨k,t⟩ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  have he : sheet (liftOff w A) = (sheet A).image z := by
    ext ⟨i,j⟩
    constructor
    · intro hz
      obtain ⟨a,b,h⟩ := lift_mem.mp (mem_sheet.mp hz)
      exact mem_image.mpr ⟨(⟨i,a⟩,⟨j,b⟩),mem_sheet.mpr h,rfl⟩
    · intro hz
      obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hz
      change (a.val,b.val) = (i,j) at he
      cases he
      exact mem_sheet.mpr (lift_old.mpr (mem_sheet.mp hab))
  rw [← sheet_card,← sheet_card,he,card_image_of_injective _ hi]

lemma away_count (G : Board X X) (w : X) : marks (away G w) = marks (mute G w) := by
  rw [← lift_count w (away G w),lift_away]

lemma card_other (w : X) : (Fintype.card (Other w) : ℤ) = (Fintype.card X : ℤ) - 1 := by
  have he : Fintype.card (Other w) = Fintype.card X - 1 := by
    rw [show Fintype.card (Other w) = _ from Fintype.card_subtype_compl (fun x => x = w)]
    simp
  have hp := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨w⟩)
  omega

lemma Simple.away_graph (g : Simple G) (w : X) : Simple (away G w) := by
  refine ⟨sym_of_mem (fun _ _ h => away_mem.mpr (g.flip (away_mem.mp h))),
    fun i h => g.diag _ (away_mem.mp h),?_⟩
  apply free_of_rect
  intro i j p x hn hp h1 h2 h3 h4
  exact hp (Subtype.ext (g.free.rect (fun h => hn (Subtype.ext h))
    (away_mem.mp h1) (away_mem.mp h2) (away_mem.mp h3) (away_mem.mp h4)))

lemma lift_simple {w : X} {A : Board (Other w) (Other w)} (g : Simple A) :
    Simple (liftOff w A) := by
  constructor
  · apply sym_of_mem
    intro i j h
    obtain ⟨hj,hi,h⟩ := lift_mem.mp h
    exact lift_mem.mpr ⟨hi,hj,g.flip h⟩
  · intro i hi
    obtain ⟨a,_,h⟩ := lift_mem.mp hi
    exact g.diag ⟨i,a⟩ h
  · apply free_of_rect
    intro i j p x hn hp h1 h2 h3 h4
    obtain ⟨hi,hp',h1⟩ := lift_mem.mp h1
    obtain ⟨_,hx,h2⟩ := lift_mem.mp h2
    obtain ⟨hj,_,h3⟩ := lift_mem.mp h3
    obtain ⟨_,_,h4⟩ := lift_mem.mp h4
    have he := g.free.rect (show (⟨i,hi⟩ : Other w) ≠ ⟨j,hj⟩ from
      fun h => hn (congrArg Subtype.val h)) h1 h2 h3 h4
    exact hp (congrArg Subtype.val he)


end
end HMY
