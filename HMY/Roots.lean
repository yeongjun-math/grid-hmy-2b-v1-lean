module

public import HMY.Packing

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- A largest family of deficient rows with pairwise intersecting supports. -/
structure Roots (q : ℤ) (B : Board X X) (I : Finset X) : Prop where
  sub : I ⊆ thin q B
  meets : Uniform (meetRel B) I
  largest : ∀ T : Finset X, T ⊆ thin q B → Uniform (meetRel B) T → #T ≤ #I

lemma roots_exist (q : ℤ) (B : Board X X) : ∃ I, Roots q B I := by
  classical
  let D := (thin q B).powerset.filter (Uniform (meetRel B))
  have he : D.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by intro i hi; simp at hi⟩⟩
  obtain ⟨I,hI,hm⟩ := exists_max_image D card he
  obtain ⟨hi,hp⟩ := mem_filter.mp hI
  exact ⟨I,mem_powerset.mp hi,hp,fun T ht hu =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr ht,hu⟩)⟩

def rootPart (q : ℤ) (B : Board X X) (I : Finset X) (i : X) :=
  (thin q B).filter fun x => ∀ j ∈ I, j ≠ i → x ≠ j ∧ B x ∩ B j ≠ ∅

lemma part_iff {I : Finset X} {x i : X} : x ∈ rootPart q B I i ↔
    x ∈ thin q B ∧ ∀ j ∈ I, j ≠ i → x ≠ j ∧ meetRel B x j := mem_filter

namespace Roots
variable {I : Finset X} {i j x y : X} (d : Roots q B I)
include d

lemma cover (hx : x ∈ thin q B) : x ∈ I ∨ ∃ i ∈ I, x ∈ gaps q B i := by
  by_cases h : x ∈ I
  · exact Or.inl h
  right
  by_contra! hn
  have hu : Uniform (meetRel B) (insert x I) := by
    apply uniform_insert (meet_flip B) d.meets
    intro i hi he
    exact hn i hi (mem_inter.mpr ⟨mem_miss.mpr
      ⟨fun e => h (e.symm ▸ hi),by rwa [inter_comm]⟩,hx⟩)
  have := d.largest (insert x I) (insert_subset hx d.sub) hu
  rw [card_insert_of_notMem h] at this
  omega

lemma own (hi : i ∈ I) : i ∈ rootPart q B I i :=
  part_iff.mpr ⟨d.sub hi,fun j hj hn => ⟨hn.symm,d.meets i hi j hj hn.symm⟩⟩

lemma direct (hx : x ∈ rootPart q B I i) (h : x ∉ I) : x ∈ gaps q B i := by
  obtain ⟨k,hk,he⟩ := (d.cover (part_iff.mp hx).1).resolve_left h
  by_cases hn : k = i
  · rwa [← hn]
  exact False.elim (((part_iff.mp hx).2 k hk hn).2
    (by rw [inter_comm]; exact (mem_miss.mp (mem_inter.mp he).1).2))

omit d in
lemma origin (hx : x ∈ rootPart q B I i) (h : x ∈ I) : x = i := by
  by_contra hn
  exact ((part_iff.mp hx).2 x h hn).1 rfl

lemma pack (hi : i ∈ I) : Packing B (rootPart q B I i) := by
  intro x hx y hy hxy
  by_contra he
  have hm : Uniform (meetRel B) (I.erase i) :=
    fun a ha b hb => d.meets a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have h1 := part_iff.mp hx
  have h2 := part_iff.mp hy
  have ht := uniform_insert (meet_flip B) hm (i := x)
    (fun j hj => (h1.2 j (mem_erase.mp hj).2 (mem_erase.mp hj).1).2)
  have ht' := uniform_insert (meet_flip B) ht (i := y) (by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact meet_flip B _ _ he
    · exact (h2.2 j (mem_erase.mp h).2 (mem_erase.mp h).1).2)
  have hl := d.largest _ (insert_subset h2.1 (insert_subset h1.1
    ((erase_subset _ _).trans d.sub))) ht'
  have hn (v : X) (hv : v ∈ rootPart q B I i) : v ∉ I.erase i := by
    intro h
    exact (mem_erase.mp h).1 (origin hv (mem_erase.mp h).2)
  rw [card_insert_of_notMem (show y ∉ insert x (I.erase i) by simp [hxy.symm, hn y hy]),
      card_insert_of_notMem (hn x hx)] at hl
  have := card_erase_add_one hi
  omega

lemma unique (hi : i ∈ I) (hx : x ∈ rootPart q B I i) (hy : x ∈ rootPart q B I j) :
    i = j := by
  by_cases he : x ∈ I
  · exact (origin hx he).symm.trans (origin hy he)
  by_contra hn
  have ht := (mem_miss.mp (mem_inter.mp (d.direct hx he)).1).2
  exact ((part_iff.mp hy).2 i hi hn).2 (by rwa [inter_comm])

end Roots

end
end HMY
