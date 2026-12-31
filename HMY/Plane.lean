module

public import HMY.Upper
public import Mathlib.Algebra.CharP.Two
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


namespace Affine
abbrev Point (F : Type) := Option (F ⊕ (F × F))
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def tip (F : Type) : Point F := none
def ray (a : F) : Point F := some (.inl a)
def pt (a b : F) : Point F := some (.inr (a,b))

def mat (F : Type) [Field F] [Fintype F] [DecidableEq F] : Board (Point F) (Point F)
  | none => insert (tip F) (univ.image ray)
  | some (.inl a) => insert (tip F) (univ.image (pt a))
  | some (.inr (a,b)) => insert (ray a) (univ.image (fun t => pt t (a*t-b)))

def ord (F : Type) [Fintype F] : ℤ := Fintype.card F

lemma card_point (F : Type) [Fintype F] :
    (Fintype.card (Point F) : ℤ) = (ord F)^2 + ord F + 1 := by
  simp [Point,ord]
  ring

lemma ray_inj : Function.Injective (ray : F → Point F) := by
  intro a b he; simpa [ray] using he

lemma pt_inj (a : F) : Function.Injective (pt a) := by
  intro b c he; simpa [pt] using he

lemma line_inj (a b : F) : Function.Injective (fun t => pt t (a*t-b)) := by
  intro u v he
  simp only [pt,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at he
  exact he.1

lemma size (x : Point F) : (#(mat F x) : ℤ) = ord F + 1 := by
  rcases x with _|(a|⟨a,b⟩)
  · rw [mat,card_insert_of_notMem (by simp [tip,ray]),card_image_of_injective _ ray_inj]
    simp [ord]
  · rw [mat,card_insert_of_notMem (by simp [tip,pt]),card_image_of_injective _ (pt_inj a)]
    simp [ord]
  · rw [mat,card_insert_of_notMem (by simp [ray,pt]),card_image_of_injective _ (line_inj a b)]
    simp [ord]

lemma sym (F : Type) [Field F] [Fintype F] [DecidableEq F] : dual (mat F) = mat F := by
  apply sym_of_mem
  rintro (_|(a|⟨a,b⟩)) (_|(c|⟨c,d⟩)) <;> simp [mat,tip,ray,pt,eq_comm]
  intro h
  rw [h]
  ring

lemma reg (F : Type) [Field F] [Fintype F] [DecidableEq F] : Regular (ord F) (mat F) := by
  have he (x : Point F) : f (ord F) (mat F) x = 0 := by rw [f,size]; omega
  exact ⟨he,by rw [sym]; exact he⟩

lemma meet_tip_ray (a : F) : #(mat F none ∩ mat F (some (.inl a))) ≤ 1 := by
  have he : mat F none ∩ mat F (some (.inl a)) ⊆ {none} := by
    rintro (_|(t|⟨t,u⟩)) <;> simp [mat,tip,ray,pt]
  exact (card_le_card he).trans (by simp)

lemma meet_tip_pt (a b : F) : #(mat F none ∩ mat F (some (.inr (a,b)))) ≤ 1 := by
  have he : mat F none ∩ mat F (some (.inr (a,b))) ⊆ {ray a} := by
    rintro (_|(t|⟨t,u⟩)) <;> simp [mat,tip,ray,pt]
  exact (card_le_card he).trans (by simp)

lemma meet_rays (a c : F) (h : a ≠ c) :
    #(mat F (some (.inl a)) ∩ mat F (some (.inl c))) ≤ 1 := by
  have he : mat F (some (.inl a)) ∩ mat F (some (.inl c)) ⊆ {none} := by
    rintro (_|(t|⟨t,u⟩)) <;> simp [mat,tip,pt]
    grind
  exact (card_le_card he).trans (by simp)

lemma meet_ray_pt (c a b : F) :
    #(mat F (some (.inl c)) ∩ mat F (some (.inr (a,b)))) ≤ 1 := by
  have he : mat F (some (.inl c)) ∩ mat F (some (.inr (a,b))) ⊆ {pt c (a*c-b)} := by
    rintro (_|(t|⟨t,u⟩)) <;> simp [mat,tip,ray,pt]
    grind
  exact (card_le_card he).trans (by simp)

lemma meet_pts (a b c d : F) (h : (a,b) ≠ (c,d)) :
    #(mat F (some (.inr (a,b))) ∩ mat F (some (.inr (c,d)))) ≤ 1 := by
  by_cases hac : a = c
  · subst c
    have he : mat F (some (.inr (a,b))) ∩ mat F (some (.inr (a,d))) ⊆ {ray a} := by
      rintro (_|(t|⟨t,u⟩)) <;> simp [mat,ray,pt]
      grind
    exact (card_le_card he).trans (by simp)
  apply card_le_one.mpr
  have aff {x : Point F} (hx : x ∈ mat F (some (.inr (a,b))) ∩ mat F (some (.inr (c,d)))) :
      ∃ t, x = pt t (a*t-b) ∧ (a-c)*t = b-d := by
    rcases x with _|(t|⟨t,u⟩) <;> simp [mat,ray,pt] at hx ⊢
    · grind
    · exact ⟨hx.1.symm,by linear_combination hx.1 - hx.2⟩
  intro x hx y hy
  obtain ⟨u,hu,hu'⟩ := aff hx
  obtain ⟨v,hv,hv'⟩ := aff hy
  have huv := mul_left_cancel₀ (sub_ne_zero.mpr hac) (hu'.trans hv'.symm)
  rw [hu,hv,huv]

theorem free (F : Type) [Field F] [Fintype F] [DecidableEq F] : Free (mat F) := by
  rintro (_|(a|⟨a,b⟩)) (_|(c|⟨c,d⟩)) h
  · exact False.elim (h rfl)
  · exact meet_tip_ray c
  · exact meet_tip_pt c d
  · rw [inter_comm]; exact meet_tip_ray a
  · exact meet_rays a c (by simpa using h)
  · exact meet_ray_pt a c d
  · rw [inter_comm]; exact meet_tip_pt a b
  · rw [inter_comm]; exact meet_ray_pt c a b
  · exact meet_pts a b c d (by simpa using h)
end Affine


end
end HMY
