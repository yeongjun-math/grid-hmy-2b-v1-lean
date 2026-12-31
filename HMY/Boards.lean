module

public import HMY.Walk
public import Mathlib.Data.Finset.Max
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- Total deficiency on one side. If the two sizes coincide, it is independent of orientation. -/
def deficit (q : ℤ) (B : Board X Y) : ℤ := ∑ i, f q B i
def marks (B : Board X Y) : ℤ := ∑ i, (#(B i) : ℤ)
def Bounded (q : ℤ) (B : Board X Y) : Prop :=
  (∀ i, 0 ≤ f q B i) ∧ (∀ p, 0 ≤ f q (dual B) p)
def Regular (q : ℤ) (B : Board X Y) : Prop :=
  (∀ i, f q B i = 0) ∧ (∀ p, f q (dual B) p = 0)
def Enlarge (A B : Board X Y) : Prop := ∀ i, A i ⊆ B i
def Completes (q : ℤ) (A B : Board X Y) : Prop := Enlarge A B ∧ Free B ∧ Regular q B
def thin (q : ℤ) (B : Board X Y) := univ.filter (fun i => 0 < f q B i)
def J (q : ℤ) (B : Board X Y) (i : X) : ℤ := #(B i ∩ thin q (dual B))

lemma marks_dual (A : Board X Y) : marks (dual A) = marks A := by
  have he (V : Type) [Fintype V] [DecidableEq V] (s : Finset V) :
      (#s : ℤ) = ∑ v, if v ∈ s then (1 : ℤ) else 0 := by
    simp
  unfold marks
  conv_lhs => arg 2; ext x; rw [he]
  conv_rhs => arg 2; ext x; rw [he]
  simp_rw [mem_dual]
  rw [sum_comm]

lemma deficit_eq (q : ℤ) (A : Board X Y) :
    deficit q A = (Fintype.card X : ℤ) * (q+1) - marks A := by
  simp [deficit, f, marks, sum_sub_distrib]

lemma deficit_dual (q : ℤ) (B : Board X Y)
    (he : Fintype.card X = Fintype.card Y) :
    deficit q (dual B) = deficit q B := by
  simp [deficit_eq, he, marks_dual]

lemma Bounded.dual_bd (bd : Bounded q B) : Bounded q (dual B) := by
  simpa [Bounded] using And.intro bd.2 bd.1

lemma Enlarge.dual_enlarge (h : Enlarge A B) : Enlarge (dual A) (dual B) := by
  intro x i hi
  exact mem_dual.mpr (h i (mem_dual.mp hi))

lemma Enlarge.trans {C : Board X Y} (h : Enlarge A B) (g : Enlarge B C) :
    Enlarge A C := fun i => Subset.trans (h i) (g i)

lemma nonneg_def (bd : Bounded q B) : 0 ≤ deficit q B :=
  sum_nonneg fun i _ => bd.1 i

lemma c_nn (bd : Bounded q B) (i : X) : 0 ≤ c q B i :=
  sum_nonneg fun p _ => bd.2 p

lemma def_le (bd : Bounded q B) (i : X) : f q B i ≤ deficit q B :=
  single_le_sum (fun x _ => bd.1 x) (mem_univ i)

lemma sum_le_def (bd : Bounded q B) (s : Finset X) : ∑ x ∈ s, f q B x ≤ deficit q B :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => bd.1 i)

lemma card_le_k (bd : Bounded q B) (i : X) : (#(B i) : ℤ) ≤ q+1 :=
  sub_nonneg.mp (bd.1 i)

lemma Bounded.regular_of_zero (bd : Bounded q B) (he : Fintype.card X = Fintype.card Y)
    (hz : deficit q B = 0) : Regular q B := by
  constructor
  · exact fun i => le_antisymm ((def_le bd i).trans hz.le) (bd.1 i)
  · exact fun p => le_antisymm ((def_le bd.dual_bd p).trans
      ((deficit_dual q B he).trans hz).le) (bd.2 p)

@[simp] lemma mem_thin {i : X} : i ∈ thin q B ↔ 0 < f q B i := by simp [thin]

lemma thin_count (bd : Bounded q B) (s : Finset X) :
    (#(s ∩ thin q B) : ℤ) ≤ ∑ i ∈ s, f q B i := by
  rw [inter_comm, card_inter_sum]
  apply sum_le_sum
  intro i _
  have := bd.1 i
  simp only [mem_thin]
  split <;> omega

lemma card_thin_le (bd : Bounded q B) : (#(thin q B) : ℤ) ≤ deficit q B := by
  simpa [deficit] using thin_count bd univ

lemma mass_other (bd : Bounded q B) (s : Finset X) (i : X) (hi : i ∉ s)
    (hs : ∀ j ∈ s, 0 < f q B j) :
    (#s : ℤ) + f q B i ≤ deficit q B := by
  have h := sum_le_def bd (insert i s)
  rw [sum_insert hi] at h
  have hh : ∑ _j ∈ s, (1 : ℤ) ≤ ∑ j ∈ s, f q B j :=
    sum_le_sum fun j hj => hs j hj
  simp at hh
  omega

lemma fullMiss_lower (hB : Free B) (bd : Bounded q B)
    (size : (Fintype.card X : ℤ) = q^2+q+1+h) (i : X) :
    (q+1)*f q B i + h - deficit q B ≤ (#(fullMiss q B i) : ℤ) := by
  let S := miss B i \ fullMiss q B i
  have hi : i ∉ S := by simp [S]
  have hs (j : X) (hj : j ∈ S) : 0 < f q B j := by
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    have := bd.1 j
    have hne : f q B j ≠ 0 := fun he => hn (mem_filter.mpr ⟨hj,he⟩)
    omega
  have ca := mass_other bd S i hi hs
  have hb : #S + #(fullMiss q B i) = #(miss B i) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have he := degree hB q h size i
  have hc := c_nn bd i
  rw [add_mul, one_mul]
  omega

/-- The two column supports have no other common row, so the combined weight is at most D. -/
lemma connector (hB : Free B) (bd : Bounded q B)
    (size : (Fintype.card Y : ℤ) = q^2+q+1+h)
    {i y : X} {x p : Y} (hip : p ∉ B i) (hix : x ∈ B i)
    (hyx : x ∈ B y) (hyp : p ∈ B y) :
    r B i p ≤ h + f q (dual B) x * f q (dual B) p + deficit q B := by
  have hm := (reserve_sum i hix).trans (column_meeting hB q h size hip hix hyx hyp)
  have hxp : x ≠ p := fun he => hip (he ▸ hix)
  have he := hB.dual_free.meet_eq hxp (mem_dual.mpr hyx) (mem_dual.mpr hyp)
  have hh : (∑ t ∈ dual B x ∪ dual B p, f q B t) +
        (∑ t ∈ dual B x ∩ dual B p, f q B t) =
        (∑ t ∈ dual B x, f q B t) + (∑ t ∈ dual B p, f q B t) := sum_union_inter
  rw [he, sum_singleton] at hh
  have hle := sum_le_def bd (dual B x ∪ dual B p)
  simp only [c,dual_dual] at hm
  omega

end
end HMY
