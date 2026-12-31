module

public import HMY.Plane

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def offDiag (B : Board X X) : Board X X := fun i => (B i).erase i

@[simp] lemma mem_offDiag {i j : X} : j ∈ offDiag B i ↔ j ≠ i ∧ j ∈ B i := mem_erase

lemma off_looped (hB : Free B) (hs : dual B = B) : Looped (offDiag B) B := by
  have he : Enlarge (offDiag B) B := fun i => erase_subset i (B i)
  have hu : dual (offDiag B) = offDiag B := by
    apply sym_of_mem
    intro i j h
    obtain ⟨h1,h2⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨h1.symm,(sym_mem hs).mp h2⟩
  exact ⟨⟨hu,fun _ => notMem_erase _ _,hB.sub he⟩,hB,hs,he,
    fun _ _ h hn => mem_offDiag.mpr ⟨hn,h⟩⟩

namespace Affine
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev base (F : Type) [Field F] [Fintype F] [DecidableEq F] := offDiag (mat F)
def pair (F : Type) [Field F] [DecidableEq F] : Finset (Point F) := {tip F,ray (0:F)}

lemma polar (F : Type) [Field F] [Fintype F] [DecidableEq F] : Polar (ord F) (base F) :=
  ⟨card_point F,mat F,off_looped (free F) (sym F),reg F⟩

lemma line_self [CharP F 2] (a b : F) :
    pt a b ∈ mat F (pt a b) ↔ a = 0 := by
  have he : pt a b ∈ mat F (pt a b) ↔ a*a-b=b := by
    simp [mat,pt,ray]
  rw [he,sub_eq_iff_eq_add,CharTwo.add_self_eq_zero,mul_eq_zero]
  simp

lemma absolute [CharP F 2] :
    loops (mat F) = insert (tip F) (univ.image (pt (0:F))) := by
  ext x
  rcases x with _|(a|⟨a,b⟩)
  · simp [mat,tip]
  · simp [mat,tip,pt]
  · rw [mem_loops,show (some (.inr (a,b)) : Point F) = pt a b from rfl,line_self]
    simp [pt,tip,eq_comm]

lemma abs_count [CharP F 2] : (#(loops (mat F)) : ℤ) = ord F + 1 := by
  rw [absolute,card_insert_of_notMem (by simp [tip,pt]),
    card_image_of_injective _ (pt_inj _),card_univ,Nat.cast_add,Nat.cast_one,ord]

lemma base_count [CharP F 2] : marks (base F) = target (ord F) := by
  have he := (off_looped (free F) (sym F)).def_loop (ord F)
  have hz : deficit (ord F) (mat F) = 0 := sum_eq_zero fun i _ => (reg F).1 i
  rw [hz,deficit_eq,card_point,abs_count] at he
  unfold base target
  linarith

lemma tip_ray (a : F) : base F (tip F) ∩ base F (ray a) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro (_|(b|⟨b,c⟩)) <;> simp [base,mat,tip,pt,ray]

lemma pack_pair (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Packing (base F) (pair F) := by
  intro x hx y hy he
  simp only [pair,mem_insert,mem_singleton] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at he ⊢
  · exact False.elim (he rfl)
  · exact tip_ray _
  · rw [inter_comm]; exact tip_ray _
  · exact False.elim (he rfl)

def exampleG (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  addPoint (base F) (pair F)

theorem lower (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] :
    Simple (exampleG F) ∧ (Fintype.card (Option (Point F)) : ℤ) = (ord F)^2+ord F+2 ∧
    marks (exampleG F) = target (ord F) + 4 := by
  have g := (polar F).simple
  have hc : #(pair F) = 2 := by simp [pair,tip,ray]
  refine ⟨⟨point_sym g.sym _,?_,point_free g.free g.sym (pack_pair F)⟩,?_,?_⟩
  · rintro (_|x)
    · exact point_nn
    · exact fun h => g.diag _ (point_ss.mp h)
  · rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,card_point]
    omega
  · have he := def_new (ord F) (base F) (pair F)
    rw [deficit_eq,deficit_eq,base_count,hc,Fintype.card_option,Nat.cast_add,Nat.cast_one] at he
    rw [show ((2:ℕ):ℤ) = 2 by decide] at he
    unfold exampleG
    linarith
end Affine


end
end HMY
