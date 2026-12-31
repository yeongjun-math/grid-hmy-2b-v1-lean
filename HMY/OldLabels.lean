module

public import HMY.Restore
public import HMY.Stability
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {H Q : Board X X} {w : X}

def others (w : X) (T : Finset X) : Finset (Other w) :=
  univ.filter fun x => x.val ∈ T
@[simp] lemma mem_others {T : Finset X} {x : Other w} : x ∈ others w T ↔ x.val ∈ T := by
  simp [others]

lemma other_card {T : Finset X} (hn : w ∉ T) : #(others w T) = #T := by
  rw [← card_image_of_injective _ (Subtype.val_injective (p:=fun x => x≠w))]
  congr 1
  ext i
  exact ⟨fun h => by obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact mem_others.mp hx,
    fun h => mem_image.mpr ⟨⟨i,fun e => hn (e ▸ h)⟩,mem_others.mpr h,rfl⟩⟩

lemma other_touch (H : Board X X) {T : Finset X} (x : Other w) :
    touch (away H w) (others w T) x = touch (mute H w) T x.val := by
  have he : (away H w x ∩ others w T).image Subtype.val = mute H w x.val ∩ T := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨mem_mute.mpr ⟨away_mem.mp h₁,x.property,j.property⟩,mem_others.mp h₂⟩
    · intro hi
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
      obtain ⟨h,_,hn⟩ := mem_mute.mp h₁
      exact mem_image.mpr ⟨⟨i,hn⟩,mem_inter.mpr ⟨away_mem.mpr h,mem_others.mpr h₂⟩,rfl⟩
  rw [touch,touch,← he,card_image_of_injective _ Subtype.val_injective]

lemma other_toll (H : Board X X) (T : Finset X) (w : X) :
    toll (away H w) (others w T) = toll (mute H w) T := by
  have h₁ : toll (away H w) (others w T) =
      ∑ i ∈ univ.erase w, pairs (touch (mute H w) T i) := by
    apply sum_bij (fun x _ => x.val)
    · intro x _
      exact mem_erase.mpr ⟨x.property,mem_univ _⟩
    · intro i _ j _ h
      exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i,(mem_erase.mp hi).1⟩,mem_univ _,rfl⟩
    · intro x _
      rw [other_touch]
  rw [h₁,toll]
  have h := sum_erase_add univ (fun i => pairs (touch (mute H w) T i)) (mem_univ w)
  simpa only [touch,mute_self,empty_inter,card_empty,Nat.cast_zero,show pairs 0=0 from rfl,add_zero] using h

lemma plain_away (h : Plain H) (w : X) : Plain (away H w) :=
  ⟨sym_of_mem fun _ _ e => away_mem.mpr (h.flip (away_mem.mp e)),
    fun i hi => h.diag i.val (away_mem.mp hi)⟩

lemma attach_away (h : Plain H) (p : AwayPlane q w Q) (en : Enlarge (mute H w) Q)
    {s : ℤ} (he : marks H - marks Q = 2*s) :
    Attachment (away Q w) (away H w) (others w (H w)) s ∧
      2*(copies H:ℤ) = toll (away H w) (others w (H w)) := by
  have hh : Enlarge (away H w) (away Q w) := by
    intro i j h
    exact away_mem.mpr (en _ (mem_mute.mpr ⟨away_mem.mp h,i.property,j.property⟩))
  have a := plain_away h w
  have g := p.polar.simple
  refine ⟨⟨g,⟨a.sym,a.diag,g.free.sub hh⟩,hh,?_⟩,?_⟩
  · rw [away_count,away_count,mute_id p.simple p.isolated,h.mute_count,other_card (h.diag _)]
    omega
  · rw [other_toll]
    exact attachment_count h (p.simple.free.sub en)


end
end HMY
