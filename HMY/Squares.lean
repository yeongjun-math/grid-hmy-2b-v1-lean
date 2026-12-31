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


/-- Only ordinary symmetry and a zero diagonal. Four-cycles are allowed. -/
structure Plain (G : Board X X) : Prop where
  sym : dual G = G
  diag : ∀ i, i ∉ G i

lemma Simple.plain (a : Simple G) : Plain G := ⟨a.sym,a.diag⟩
lemma Plain.flip (a : Plain G) {x y : X} (h : y ∈ G x) : x ∈ G y := (sym_mem a.sym).mp h
lemma Plain.ne (a : Plain G) {x y : X} (h : y ∈ G x) : y ≠ x :=
  fun e => a.diag x (e ▸ h)

def around (G : Board X X) (i j k l : X) : Prop :=
  j ∈ G i ∧ k ∈ G j ∧ l ∈ G k ∧ i ∈ G l ∧ i ≠ k ∧ j ≠ l

abbrev Quad (X : Type) := X × X × X × X

/-- Starting position and direction are both distinguished. -/
def squares (G : Board X X) : Finset (Quad X) :=
  univ.filter fun z => z.2.1 ∈ G z.1 ∧ z.2.2.1 ∈ G z.2.1 ∧ z.2.2.2 ∈ G z.2.2.1 ∧
    z.1 ∈ G z.2.2.2 ∧ z.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2

@[simp] lemma in_squares {i j k l : X} : (i,j,k,l) ∈ squares G ↔ around G i j k l := by
  simp only [squares,around,mem_filter,mem_univ,true_and]

lemma around.turn {i j k l : X} (h : around G i j k l) : around G j k l i := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨b,c,d,a,f,e.symm⟩

lemma around.mono {i j k l : X} (en : Enlarge G B) (h : around G i j k l) : around B i j k l := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨en _ a,en _ b,en _ c,en _ d,e,f⟩

lemma square_sub (en : Enlarge G B) : squares G ⊆ squares B := by
  rintro ⟨i,j,k,l⟩ h
  exact in_squares.mpr ((in_squares.mp h).mono en)

lemma empty_squares (g : Plain G) : squares G = ∅ ↔ Free G := by
  constructor
  · intro he
    apply free_of_rect
    intro i k j l h1 h2 a b c d
    have hv := in_squares.mpr (show around G i j k l from ⟨a,g.flip c,d,g.flip b,h1,h2⟩)
    rw [he] at hv
    exact notMem_empty _ hv
  · intro hf
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j,k,l⟩ h
    obtain ⟨a,b,c,d,e,f⟩ := in_squares.mp h
    exact f (hf.rect e a (g.flip d) (g.flip b) c)


end
end HMY
