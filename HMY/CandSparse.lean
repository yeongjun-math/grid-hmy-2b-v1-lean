module

public import HMY.CandCollision

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Full
open Removal Lift
open Twin (Wt)
variable {C H Q : Board X X} {s i j k l m u v w x y z a b t : X}
variable {D E F M P V : Wt X} {T S L J B₀ : Finset X}
variable {e : ℤ}
set_option exponentiation.threshold 10000

def Slim (D : Wt X) (L : Finset X) : Prop := ∀ i ∈ L, (∑ j ∈ L, D i j) ≤ 1

lemma Slim.mono (h : Slim D L) (hd : nn D) (hs : T ⊆ L) : Slim D T :=
  fun i hi => (weight_mono (hd i) hs).trans (h i (hs hi))

lemma Slim.bound (h : Slim D L) (hd : nn D) (hi : i ∈ L) (hj : j ∈ L) :
    D i j ≤ 1 := (single_le_sum (f:=D i) (fun _ _ => hd i _) hj).trans (h i hi)

lemma Slim.unique (h : Slim D L) (hd : nn D) (hi : i ∈ L) (hj : j ∈ L) (hl : l ∈ L)
    (h₁ : 0 < D i j) (h₂ : 0 < D i l) : j = l := by
  by_contra hn
  have hs : ({j,l}:Finset X) ⊆ L := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hj
    exact hl
  have he := (weight_mono (hd i) hs).trans (h i hi)
  simp only [sum_insert (by simp [hn] : j ∉ ({l}:Finset X)),sum_singleton] at he
  omega

lemma slim_of (hd : nn D) (h : ∀ i ∈ L, ∀ j ∈ L, ∀ l ∈ L, 0 < D i j →
    0 < D i l → (j = l → 2 ≤ D i j) → False) : Slim D L := by
  intro i hi
  by_cases hh : ∃ j ∈ L, 0 < D i j
  · obtain ⟨j,hj,ht⟩ := hh
    rw [sum_eq_single_of_mem j hj]
    · by_contra! hn
      exact h i hi j hj j hj ht ht (by omega)
    intro l hl hn
    by_contra he
    exact h i hi j hj l hl ht (lt_of_le_of_ne (hd _ _) (Ne.symm he)) (fun e => (hn e.symm).elim)
  push Not at hh
  exact (sum_nonpos (fun j hj => hh j hj)).trans (by norm_num)

namespace Candidate
variable (p : Candidate q A)
include p

lemma half_sparse (hq : 10^1400 ≤ q) (hd : Side A D) :
    ∃ S : Finset X, (#S:ℤ) ≤ 10^1360*q ∧ Slim D (univ \ S) := by
  obtain ⟨B₁,hB₁,h₁⟩ := p.rare_neighbors _ (by norm_num) (p.scarce_many (by omega) hd)
  obtain ⟨B₂,hB₂,h₂⟩ := p.pressure_screen (w:=10^1350) (by norm_num)
  obtain ⟨B₃,hB₃,h₃⟩ := p.few_defect_neighbors (w:=10^435) (by norm_num)
  let S := univ.filter (fun i => 10^900 < pressure A i)
  have hs : 10^6*(10^435)^2*(#S:ℤ) ≤ q^2 := by
    have h : 10^900*(#S:ℤ) ≤ 10*q^2 := p.pressure_huge _
    linarith only [h,Int.natCast_nonneg (#S),sq_nonneg q]
  obtain ⟨B₄,hB₄,h₄⟩ := p.shadow_cover (w:=10^435) (by norm_num) hs
  let K := B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ defects q A
  refine ⟨K,?_,?_⟩
  · have := card_union_le B₁ B₂
    have := card_union_le (B₁ ∪ B₂) B₃
    have := card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
    have := card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄) (defects q A)
    have := p.gap_places
    unfold K
    omega
  have hg (i : X) (hi : i ∈ univ \ K) :
      i ∉ B₁ ∧ i ∉ B₂ ∧ i ∉ B₃ ∧ i ∉ B₄ ∧ f q A i = 0 := by
    simp only [K,defects,mem_sdiff,mem_union,mem_univ,mem_filter,true_and,not_or,
      ne_eq,not_not] at hi
    exact ⟨hi.1.1.1.1,hi.1.1.1.2,hi.1.1.2,hi.1.2,hi.2⟩
  apply slim_of hd.nnD
  intro i hi j hj l hl he hf hn
  obtain ⟨ia,ib,ic,id,_⟩ := hg i hi
  obtain ⟨_,jb,_,jd,jf⟩ := hg j hj
  obtain ⟨_,lb,_,_,lf⟩ := hg l hl
  have hu (y : X) (hy : y ∉ S) : pressure A y ≤ 10^900 := by simpa [S] using hy
  have hh := p.double_sum hd jf lf he hf hn (by norm_num) hu
  linarith only [hh,hq,h₁ i ia,h₂ i ib,h₂ j jb,h₂ l lb,h₃ i ic,h₄ i id j jd,
    pressure_nn A j,pressure_nn A l,pressure_nn A i,p.pos]

/-- Simultaneously, the repeated and missing relations on the remainder are
binary with at most one entry per row. The deleted vertices include every
nonregular label. -/
theorem both_sparse (hq : 10^1400 ≤ q) :
    ∃ S : Finset X, (#S:ℤ) ≤ 10^1361*q ∧ defects q A ⊆ S ∧
      Slim (R A) (univ \ S) ∧ Slim (U A) (univ \ S) := by
  obtain ⟨B,hB,h₁⟩ := p.half_sparse hq (Or.inl rfl : Side A (R A))
  obtain ⟨C,hC,h₂⟩ := p.half_sparse hq (Or.inr rfl : Side A (U A))
  refine ⟨B ∪ C ∪ defects q A,?_,subset_union_right,h₁.mono (R_nn _) ?_,
    h₂.mono (U_nn _) ?_⟩
  · have := card_union_le B C
    have := card_union_le (B ∪ C) (defects q A)
    have := p.gap_places
    omega
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2
      (mem_union_left _ (mem_union_left _ h))⟩
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2
      (mem_union_left _ (mem_union_right _ h))⟩

end Candidate

end Full

end
end HMY
