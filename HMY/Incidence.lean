module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
Signed incidence counts on two arbitrary finite label sets.
The rows and columns need not be identified, regular, or bounded in size.
All sums involving deficiencies are over the integers.
-/

@[expose] public section

namespace HMY
open Finset
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
abbrev Board (X Y : Type) := X → Finset Y

def dual (B : Board X Y) : Board Y X :=
  fun p => univ.filter (fun i => p ∈ B i)

omit [Fintype Y] [DecidableEq X] in
@[simp] lemma mem_dual {B : Board X Y} {i : X} {p : Y} :
    i ∈ dual B p ↔ p ∈ B i := by simp [dual]

@[simp] lemma dual_dual (B : Board X Y) : dual (dual B) = B := by
  funext i
  ext p
  simp

def Free (B : Board X Y) : Prop := ∀ i j, i ≠ j → #(B i ∩ B j) ≤ 1

omit [Fintype Y] in
lemma Free.dual_free {B : Board X Y} (hB : Free B) : Free (dual B) := by
  intro p r hpr
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_inter, mem_dual] at hi hj
  by_contra hij
  exact hpr (card_le_one.mp (hB i j hij) _ (mem_inter.mpr ⟨hi.1,hj.1⟩) _
    (mem_inter.mpr ⟨hi.2,hj.2⟩))

omit [Fintype X] [Fintype Y] [DecidableEq X] in
lemma Free.meet_eq {B : Board X Y} (hB : Free B) {i j : X} {p : Y}
    (hij : i ≠ j) (hi : p ∈ B i) (hj : p ∈ B j) : B i ∩ B j = {p} := by
  have hp : p ∈ B i ∩ B j := mem_inter.mpr ⟨hi,hj⟩
  ext a
  exact ⟨fun ha => mem_singleton.mpr (card_le_one.mp (hB i j hij) _ ha _ hp),
    fun ha => (mem_singleton.mp ha).symm ▸ hp⟩

def miss (B : Board X Y) (i : X) : Finset X :=
  univ.filter (fun j => j ≠ i ∧ B i ∩ B j = ∅)

omit [Fintype Y] in
@[simp] lemma mem_miss {B : Board X Y} {i j : X} :
    j ∈ miss B i ↔ j ≠ i ∧ B i ∩ B j = ∅ := by simp [miss]

omit [Fintype Y] in
lemma miss_comm {B : Board X Y} {i j : X} : j ∈ miss B i ↔ i ∈ miss B j := by
  rw [mem_miss, mem_miss, inter_comm, ne_comm]

omit [Fintype Y] in
lemma not_missed {B : Board X Y} {i j : X} {p : Y}
    (hi : p ∈ B i) (hj : p ∈ B j) : j ∉ miss B i := by
  intro h
  have hm := mem_inter.mpr ⟨hi,hj⟩
  rw [(mem_miss.mp h).2] at hm
  exact notMem_empty _ hm

def f (q : ℤ) (B : Board X Y) (i : X) : ℤ := q+1 - #(B i)
def c (q : ℤ) (B : Board X Y) (i : X) : ℤ := ∑ x ∈ B i, f q (dual B) x
def r (B : Board X Y) (i : X) (p : Y) : ℤ := #(miss B i ∩ dual B p)

omit [Fintype Y] in
lemma r_nonneg (B : Board X Y) (i : X) (p : Y) : 0 ≤ r B i p :=
  Int.natCast_nonneg _

omit [Fintype X] in
lemma card_inter_sum (u v : Finset X) :
    (#(u ∩ v) : ℤ) = ∑ x ∈ v, if x ∈ u then (1 : ℤ) else 0 := by
  have hh : u ∩ v = v.filter (· ∈ u) := by ext; simp [and_comm]
  rw [hh, sum_boole]

omit [Fintype Y] in
lemma sum_meet (B : Board X Y) (i : X) (U : Finset X) :
    ∑ j ∈ U, (#(B i ∩ B j) : ℤ) = ∑ p ∈ B i, (#(dual B p ∩ U) : ℤ) := by
  simp_rw [inter_comm (B i), card_inter_sum, mem_dual]
  rw [sum_comm]

omit [Fintype Y] in
lemma meet_count {B : Board X Y} (hB : Free B) (i j : X) :
    (#(B i ∩ B j) : ℤ) =
      1 + (if i = j then (#(B i) : ℤ) - 1 else 0) -
          (if j ∈ miss B i then (1 : ℤ) else 0) := by
  by_cases h : i = j
  · subst j
    simp
  by_cases hz : B i ∩ B j = ∅
  · simp [h, hz, Ne.symm h]
  have hp : 0 < #(B i ∩ B j) := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
  have he : #(B i ∩ B j) = 1 := by have := hB i j h; omega
  simp [he,h,hz]

omit [Fintype Y] in
lemma sum_miss {B : Board X Y} (hB : Free B) (i : X) (U : Finset X) :
    ∑ p ∈ B i, (#(dual B p ∩ U) : ℤ) =
      (#U : ℤ) + (if i ∈ U then (#(B i) : ℤ) - 1 else 0) - #(miss B i ∩ U) := by
  rw [← sum_meet]
  simp_rw [meet_count hB, sum_sub_distrib, sum_add_distrib]
  rw [card_inter_sum, sum_ite_eq]
  simp

theorem two_counts {B : Board X Y} (hB : Free B) (i : X) (p : Y) :
    (#(dual B p) : ℤ) + (if p ∈ B i then (#(B i) : ℤ)-1 else 0) - r B i p =
    (#(B i) : ℤ) + (if p ∈ B i then (#(dual B p) : ℤ)-1 else 0) - r (dual B) p i := by
  have h₁ := sum_miss hB i (dual B p)
  have h₂ := sum_miss hB.dual_free p (B i)
  simp only [mem_dual, inter_comm _ (dual B p)] at h₁
  rw [← sum_meet] at h₂
  unfold r
  rw [dual_dual, inter_comm (miss B i)]
  exact h₁.symm.trans h₂

theorem two_ways {B : Board X Y} (hB : Free B) {i : X} {p : Y} (h : p ∉ B i) :
    (#(dual B p) : ℤ) - r B i p = (#(B i) : ℤ) - r (dual B) p i := by
  simpa [h] using two_counts hB i p

omit [Fintype Y] in
theorem degree {B : Board X Y} (hB : Free B) (q h : ℤ)
    (size : (Fintype.card X : ℤ) = q^2 + q + 1 + h) (i : X) :
    (#(miss B i) : ℤ) = h + q * f q B i + c q B i := by
  have hs := sum_miss hB i univ
  simp only [inter_univ, mem_univ, ite_true, card_univ, size] at hs
  unfold c f
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linear_combination hs

omit [Fintype Y] in
lemma sum_r (B : Board X Y) (i j : X) (hB : Free B) (hij : j ∉ miss B i) :
    ∑ t ∈ B j, r B i t = (#(miss B i) : ℤ) - #(miss B i ∩ miss B j) := by
  have hh := sum_miss hB j (miss B i)
  unfold r
  simpa only [hij, ite_false, add_zero, inter_comm _ (miss B i)] using hh

/-- The fourth-order incidence identity for rows meeting at y. -/
theorem meeting {B : Board X Y} (hB : Free B) (q h : ℤ)
    (size : (Fintype.card X : ℤ) = q^2 + q + 1 + h)
    {i j : X} {y : Y} (hij : i ≠ j) (hi : y ∈ B i) (hj : y ∈ B j) :
    (#(miss B i ∩ miss B j) : ℤ) + ∑ t ∈ B j, r (dual B) t i =
      h + f q B i * f q B j + c q B i + c q B j - f q (dual B) y := by
  have pair (t : Y) (ht : t ∈ B j) : t ∈ B i ↔ t = y := by
    have := hB.meet_eq hij hi hj
    exact ⟨fun hem => mem_singleton.mp (this ▸ mem_inter.mpr ⟨hem,ht⟩ : t ∈ ({y} : Finset Y)),
      fun eq => eq.symm ▸ hi⟩
  have step (t : Y) (ht : t ∈ B j) :
      r (dual B) t i = r B i t + (#(B i) : ℤ) - #(dual B t) +
        (if t = y then (#(dual B y) : ℤ) - #(B i) else 0) := by
    have hh := two_counts hB i t
    by_cases ht' : t = y
    · subst t
      simp [hi] at hh ⊢
      linarith
    · have hf := mt (pair t ht).mp ht'
      simp [ht',hf] at hh ⊢
      linarith
  rw [sum_congr rfl step, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
      sum_const, nsmul_eq_mul, sum_r B i j hB (not_missed hi hj), sum_ite_eq', ite_eq_left hj,
      degree hB q h size]
  have hc : c q B j = (#(B j) : ℤ) * (q+1) - ∑ t ∈ B j, (#(dual B t) : ℤ) := by
    unfold c f
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hc]
  unfold f
  ring

end
end HMY
