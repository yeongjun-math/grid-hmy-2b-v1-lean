module

public import HMY.Improvement

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- Fill every blank whose incidence graph has no three-path between its two labels. -/
def fill (B : Board X Y) : Board X Y :=
  fun i => univ.filter fun p => p ∈ B i ∨ paths B i p = 0

@[simp] lemma mem_fill {i : X} {p : Y} :
    p ∈ fill B i ↔ p ∈ B i ∨ paths B i p = 0 := by simp [fill]

lemma fill_dual (B : Board X Y) : fill (dual B) = dual (fill B) := by
  funext p
  ext i
  simp [paths_dual]

lemma fill_is_test (hB : Free B) {i : X} {p : Y} (hip : p ∉ B i) :
    p ∈ fill B i ↔ Free (addCell B i p) := by
  simp only [mem_fill, hip, false_or]
  exact ⟨free_addCell hB,
    fun hg => safe_of_enlarge (enlarge_cell B i p) hg hip (by simp)⟩

lemma regular_paths (hB : Free B) (hr : Regular q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    {i : X} {p : Y} (hip : p ∉ B i) :
    q+1-h ≤ paths B i p := by
  have hd := degree hB q h sx i
  have hc : c q B i = 0 := sum_eq_zero fun x _ => hr.2 x
  rw [hc,hr.1 i] at hd
  have hlen := hr.2 p
  unfold f at hlen
  have hu : #(miss B i ∩ dual B p) ≤ #(miss B i) := card_le_card inter_subset_left
  rw [paths_eq hB hip]
  unfold r
  simp at hd
  omega

/-- Existence together with the cost of every blank left unfilled. -/
theorem extend_cost {B : Board X Y} (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    (hh : 0 ≤ h) (hq : 3*deficit q B+h ≤ q)
    (hq' : deficit q B+h^2+2*h+2 ≤ q) :
    ∃ C, Completes q B C ∧ ∀ i p, p ∉ C i → q+1-h-deficit q B ≤ paths B i p := by
  have he : Fintype.card X = Fintype.card Y := by omega
  have hd := nonneg_def bd
  by_cases hz : deficit q B = 0
  · have hr := bd.regular_of_zero he hz
    refine ⟨B,⟨fun _ => Subset.refl _,hB,hr⟩,?_⟩
    intro i p hp
    rw [hz,sub_zero]
    exact regular_paths hB hr sx hp
  obtain ⟨i,p,hip,hi,hp,hs⟩ := safe_cell hB bd sx sy hh hq hq' (by omega)
  have free' := free_addCell hB hs
  have bd' := bounded_addCell bd hip hi hp
  have hd' := deficit_addCell q hip
  obtain ⟨C,⟨ha,hC,hR⟩,hcost⟩ := extend_cost free' bd' sx sy hh (by omega) (by omega)
  refine ⟨C,⟨(enlarge_cell B i p).trans ha,hC,hR⟩,?_⟩
  intro j z hjz
  have hu := hcost j z hjz
  have hl := step_paths (show z ∉ addCell B i p j from fun hh => hjz (ha j hh)) free'
  omega
termination_by (deficit q B).toNat
decreasing_by omega

lemma complete_subset_fill {C : Board X Y} (hc : Completes q B C) :
    Enlarge C (fill B) := by
  intro i p hip
  rw [mem_fill]
  by_cases he : p ∈ B i
  · exact Or.inl he
  exact Or.inr (safe_of_enlarge hc.1 hc.2.1 he hip)

theorem completion (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    (hh : 0 ≤ h) (hq : 3*deficit q B+h ≤ q)
    (hq' : deficit q B+h^2+2*h+2 ≤ q) :
    Completes q B (fill B) ∧ ∀ C, Completes q B C → C = fill B := by
  obtain ⟨C, hc, cost⟩ := extend_cost hB bd sx sy hh hq hq'
  have he : C = fill B := by
    funext i
    apply Subset.antisymm (complete_subset_fill hc i)
    intro p hp
    by_contra hn
    have hg := cost i p hn
    have hd := nonneg_def bd
    rcases mem_fill.mp hp with hm|hz
    · exact hn (hc.1 i hm)
    omega
  subst C
  refine ⟨hc,?_⟩
  intro C hC
  funext i
  apply eq_of_subset_of_card_le (complete_subset_fill hC i)
  have h₁ := hc.2.2.1 i
  have h₂ := hC.2.2.1 i
  unfold f at *
  omega

/-- A symmetric input has a symmetric simultaneous completion. -/
lemma symmetric_fill (M : Board X X) (hs : dual M = M) : dual (fill M) = fill M := by
  rw [← fill_dual,hs]

/-- A convenient natural-parameter statement of the explicit completion theorem. -/
theorem explicit_completion (q h : ℕ) (B : Board X Y)
    (sx : Fintype.card X = q^2+q+1+h) (sy : Fintype.card Y = q^2+q+1+h)
    (hB : Free B) (bd : Bounded q B)
    (hq : 3*deficit q B+h ≤ q) (hq' : deficit q B+(h:ℤ)^2+2*h+2 ≤ q) :
    Completes q B (fill B) ∧ (∀ C, Completes q B C → C = fill B) ∧
      ∀ i p, p ∉ B i → (p ∈ fill B i ↔ Free (addCell B i p)) := by
  have result := completion (q := q) (h := h) hB bd (by simp [sx]) (by simp [sy])
    (Int.natCast_nonneg _) hq hq'
  exact ⟨result.1,result.2,fun _ _ hp => fill_is_test hB hp⟩

end
end HMY
