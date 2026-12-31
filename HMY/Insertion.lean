module

public import HMY.Boards

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- Walks of length three, indexed by the intermediate row. -/
def paths (B : Board X Y) (i : X) (p : Y) : ℤ :=
  ∑ j ∈ dual B p, (#(B i ∩ B j) : ℤ)

lemma paths_dual (B : Board X Y) (i : X) (p : Y) :
    paths (dual B) p i = paths B i p := by
  unfold paths
  rw [dual_dual, sum_meet B]
  simp_rw [inter_comm _ (dual B p)]

lemma paths_nn (B : Board X Y) (i : X) (p : Y) : 0 ≤ paths B i p :=
  sum_nonneg fun _ _ => Int.natCast_nonneg _

lemma paths_eq (hB : Free B) {i : X} {p : Y} (hip : p ∉ B i) :
    paths B i p = (#(dual B p) : ℤ) - r B i p := by
  unfold paths r
  rw [sum_meet, sum_miss hB]
  simp [hip]

lemma has_path {i : X} {p : Y} :
    0 < paths B i p ↔ ∃ x y, x ∈ B i ∧ x ∈ B y ∧ p ∈ B y := by
  constructor
  · intro h
    by_contra hh
    apply (ne_of_gt h)
    apply sum_eq_zero
    intro y hy
    have he : B i ∩ B y = ∅ := by
      by_contra hn
      obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hn
      exact hh ⟨x,y,(mem_inter.mp hx).1,(mem_inter.mp hx).2,mem_dual.mp hy⟩
    simp [he]
  · rintro ⟨x,y,hi,hx,hp⟩
    have hc := card_pos.mpr (show (B i ∩ B y).Nonempty from ⟨x,mem_inter.mpr ⟨hi,hx⟩⟩)
    have hl : (#(B i ∩ B y) : ℤ) ≤ paths B i p :=
      single_le_sum (fun _ _ => Int.natCast_nonneg _) (mem_dual.mpr hp)
    omega

def addCell (B : Board X Y) (i : X) (p : Y) : Board X Y :=
  fun j => if j=i then insert p (B j) else B j

@[simp] lemma addCell_self (B : Board X Y) (i : X) (p : Y) :
    addCell B i p i = insert p (B i) := by simp [addCell]

lemma addCell_other (B : Board X Y) (i : X) (p : Y) {j : X} (hji : j ≠ i) :
    addCell B i p j = B j := by simp [addCell,hji]

@[simp] lemma mem_addCell (B : Board X Y) (i j : X) (p z : Y) :
    z ∈ addCell B i p j ↔ z ∈ B j ∨ (j = i ∧ z = p) := by
  by_cases h : j = i <;> simp [addCell,h,or_comm]

@[simp] lemma dual_addCell (B : Board X Y) (i : X) (p : Y) :
    dual (addCell B i p) = addCell (dual B) p i := by
  funext z
  ext j
  simp [and_comm]

lemma enlarge_cell (B : Board X Y) (i : X) (p : Y) : Enlarge B (addCell B i p) :=
  fun j z hz => (mem_addCell B i j p z).mpr (Or.inl hz)

lemma safe_of_enlarge (he : Enlarge A B) (hB : Free B) {i : X} {p : Y}
    (hip : p ∉ A i) (hm : p ∈ B i) : paths A i p = 0 := by
  apply le_antisymm _ (paths_nn _ _ _)
  by_contra! h
  obtain ⟨x,y,hix,hyx,hyp⟩ := has_path.mp h
  have hiy : i ≠ y := fun e => hip (e.symm ▸ hyp)
  have hxy : x = p := card_le_one.mp (hB i y hiy) _ (mem_inter.mpr ⟨he i hix,he y hyx⟩)
    _ (mem_inter.mpr ⟨hm,he y hyp⟩)
  exact hip (hxy ▸ hix)

lemma free_addCell (hB : Free B) {i : X} {p : Y} (hp : paths B i p = 0) :
    Free (addCell B i p) := by
  have each (j : X) (hji : j ≠ i) : #(insert p (B i) ∩ B j) ≤ 1 := by
    by_cases hm : p ∈ B j
    · have sub : insert p (B i) ∩ B j ⊆ {p} := by
        intro x hx
        obtain ⟨ha,hb⟩ := mem_inter.mp hx
        rcases mem_insert.mp ha with h|h
        · exact mem_singleton.mpr h
        · have := has_path.mpr (show ∃ u v, u ∈ B i ∧ u ∈ B v ∧ p ∈ B v from
            ⟨x,j,h,hb,hm⟩)
          omega
      simpa using card_le_card sub
    · have he : insert p (B i) ∩ B j = B i ∩ B j := by
        ext x
        by_cases h : x = p <;> simp [h,hm]
      rw [he]
      exact hB i j hji.symm
  intro j l hjl
  by_cases hj : j = i
  · subst j
    rw [addCell_self,addCell_other _ _ _ hjl.symm]
    exact each l hjl.symm
  by_cases hl : l = i
  · subst l
    rw [addCell_self,addCell_other _ _ _ hj,inter_comm]
    exact each j hj
  rw [addCell_other _ _ _ hj,addCell_other _ _ _ hl]
  exact hB j l hjl

lemma f_addCell (q : ℤ) {i : X} {p : Y} (hp : p ∉ B i) (j : X) :
    f q (addCell B i p) j = f q B j - (if j=i then 1 else 0) := by
  unfold f
  by_cases hj : j=i
  · subst j
    rw [addCell_self,card_insert_of_notMem hp]
    simp
    omega
  simp [addCell,hj]

lemma bounded_addCell (bd : Bounded q B) {i : X} {p : Y} (hp : p ∉ B i)
    (hi : 0 < f q B i) (hc : 0 < f q (dual B) p) :
    Bounded q (addCell B i p) := by
  constructor
  · intro j
    rw [f_addCell q hp]
    split
    next h => subst j; omega
    next => simpa using bd.1 j
  · intro x
    rw [dual_addCell,f_addCell q (show i ∉ dual B p by simpa using hp)]
    split
    next h => subst x; omega
    next => simpa using bd.2 x

lemma deficit_addCell (q : ℤ) {i : X} {p : Y} (hp : p ∉ B i) :
    deficit q (addCell B i p) = deficit q B - 1 := by
  simp only [deficit,f_addCell q hp,sum_sub_distrib]
  simp

lemma paths_univ (B : Board X Y) (i : X) (p : Y) :
    paths B i p = ∑ j, if p ∈ B j then (#(B i ∩ B j) : ℤ) else 0 := by
  simp [paths,dual,sum_filter]

lemma step_paths_ne {u i : X} {z p : Y} (hu : i ≠ u) (hg : Free (addCell B u z)) :
    paths (addCell B u z) i p ≤ paths B i p + 1 := by
  rw [paths_univ, paths_univ]
  have he : (1 : ℤ) = ∑ j : X, if j=u then (1 : ℤ) else 0 := by simp
  conv_rhs => rhs; rw [he]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : j = u
  · subst j
    have hh := hg i u hu
    rw [ite_eq_left (rfl : u=u)]
    split <;> split <;> omega
  simp [addCell_other _ _ _ h, addCell_other _ _ _ hu,h]

/-- A new incidence can create at most one path at any still blank cell. -/
lemma step_paths {u i : X} {z p : Y} (hp : p ∉ addCell B u z i)
    (hg : Free (addCell B u z)) :
    paths (addCell B u z) i p ≤ paths B i p + 1 := by
  by_cases hi : i = u
  · have h : p ≠ z := by
      intro e
      exact hp ((mem_addCell _ _ _ _ _).mpr (Or.inr ⟨hi,e⟩))
    have hfree := hg.dual_free
    rw [dual_addCell] at hfree
    rw [← paths_dual, ← paths_dual B, dual_addCell]
    exact step_paths_ne h hfree
  exact step_paths_ne hi hg

end
end HMY
