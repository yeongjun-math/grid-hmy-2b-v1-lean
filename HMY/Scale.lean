module

public import HMY.Light

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- Only the existence of these three fixed finite numbers matters.
The constants allow separate integer budgets for the exceptional sets. -/
def loopRam : ℕ := ramN 1000 (10^56)
def squareRam : ℕ := ramN (10^16) (10^19)
theorem many_colors (b : ℕ) : ∃ k : ℕ, ∀ m : ℕ, m ≤ b → 2^m ≤ k :=
  ⟨2^b,fun _ h => Nat.pow_le_pow_right (by decide) h⟩
def colors : ℕ := Classical.choose (many_colors (10^26))

structure Large (q : ℤ) : Prop where
  base : 10^200 ≤ q
  match_bound : 10^22 * (loopRam : ℤ) ≤ q
  color_bound : 10^22 * (colors : ℤ) ≤ q
  sq_bound : 10^12 * (squareRam : ℤ)^2 ≤ q

lemma eventually_large : ∃ n : ℤ, ∀ q : ℤ, n ≤ q → Large q := by
  refine ⟨max (max (10^200) (10^22*(loopRam : ℤ)))
    (max (10^22*(colors : ℤ)) (10^12 * (squareRam : ℤ)^2)),?_⟩
  intro q h
  rw [max_le_iff,max_le_iff,max_le_iff] at h
  exact ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩

lemma mark_colors {s : Finset X} (h : #s ≤ 10^26) : #s.powerset ≤ colors := by
  rw [card_powerset]
  exact Classical.choose_spec (many_colors (10^26)) _ h

def manyJ (q : ℤ) (B : Board X X) :=
  univ.filter (fun i => q ≤ 10^24*J q B i)
def tall (q : ℤ) (B : Board X X) :=
  univ.filter (fun i => 19*q ≤ 20*cp q B i)
def special (q : ℤ) (B : Board X X) :=
  high q B ∪ heavy q 16 B ∪ tall q B ∪ manyJ q B
def inside (q : ℤ) (B : Board X X) (v : X) :=
  insert v (tall q B ∪ heavy q (10^25) B)

lemma tall_bd (e : Bounds q h B) : #(tall q B) ≤ 10^14 :=
  e.near_full_bd fun _ hi => (mem_filter.mp hi).2

lemma manyJ_bd (e : Bounds q h B) (w : Large q) : #(manyJ q B) < 10^25 := by
  by_contra! he
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq he
  let U (i : X) := B i ∩ thin q B
  have hu := overlap U s (b := 1) (by decide) (by
    intro i _ j _ hij
    have ht := (card_le_card (inter_subset_inter
      (show U i ⊆ B i from inter_subset_left)
      (show U j ⊆ B j from inter_subset_left))).trans (e.free i j hij)
    exact_mod_cast ht)
  have ha : s.biUnion U ⊆ thin q B := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hi).2
  have hl (i : X) (hi : i ∈ s) : q ≤ 10^24 * (#(U i) : ℤ) := by
    have h := (mem_filter.mp (hs hi)).2
    rw [sym_J e.sym] at h
    exact h
  have ht := isum_lo hl
  rw [← mul_sum, hc] at ht
  rw [hc] at hu
  have := card_le_card ha
  have := e.thin_bd
  have := w.base
  omega

lemma special_bd (e : Bounds q h B) (w : Large q) : #(special q B) ≤ 10^26 := by
  have := e.high_bd
  have := e.heavy_bd (d := 16) (by decide)
  have := tall_bd e
  have := manyJ_bd e w
  have := card_union_le (high q B) (heavy q 16 B)
  have := card_union_le (high q B ∪ heavy q 16 B) (tall q B)
  have := card_union_le (high q B ∪ heavy q 16 B ∪ tall q B) (manyJ q B)
  unfold special
  omega

lemma inside_bd (e : Bounds q h B) (v : X) : #(inside q B v) ≤ 10^26 := by
  have := e.heavy_bd (d := 10^25) (by decide)
  have := tall_bd e
  have := card_union_le (tall q B) (heavy q (10^25) B)
  have := card_insert_le v (tall q B ∪ heavy q (10^25) B)
  unfold inside
  omega

lemma outside {z v : X} (hz : z ∉ inside q B v) :
    z ≠ v ∧ 20*cp q B z < 19*q ∧ 10^25 * posW q B z < q := by
  simp [inside,tall,not_or] at hz
  grind


end
end HMY
