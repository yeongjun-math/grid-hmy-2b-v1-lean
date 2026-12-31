module

public import HMY.CandShadow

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

def pressure (A : Board X X) (i : X) := ∑ j, tag A (i,j)^2

lemma pressure_nn (A : Board X X) (i : X) : 0 ≤ pressure A i :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma press_here (A : Board X X) (i j : X) : R A i j ≤ pressure A i := by
  have ht : tag A (i,j) ≤ tag A (i,j)^2 := by
    have := pairs_nn (tag A (i,j)); unfold pairs at this; linarith only [this]
  have h : R A i j ≤ tag A (i,j) := le_add_of_nonneg_right (U_nn A i j)
  exact (h.trans ht).trans (single_le_sum (f:=fun j => tag A (i,j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ _))

namespace Candidate
variable (p : Candidate q A)
include p

lemma shadow_cover {w : ℤ} (hw : 1 ≤ w)
    (hs : 10^6*w^2*(#S:ℤ) ≤ q^2) :
    ∃ B : Finset X, (#B:ℤ) ≤ 2*10^6*w^2*q ∧ ∀ i ∉ B, ∀ j ∉ B, w*shadow A S i j ≤ q := by
  have hq := p.pos
  have hw' : 0 < w := by omega
  let z := 10^6*w^2*q
  have hz : 1 ≤ z := by unfold z; exact show 0 < (10:ℤ)^6*w^2*q by positivity
  let P (i j : X) := q < w*shadow A S i j
  have ht (M : Finset (X × X)) (hp : ∀ e ∈ M, P e.1 e.2) (hi : Independent M)
      (hh : (#M:ℤ) ≤ z) : (#M:ℤ) ≤ z ∧ (#M:ℤ) < z := by
    refine ⟨hh,?_⟩
    by_contra! hn
    have he : (#M:ℤ) = 10^6*w^2*q := le_antisymm hh hn
    have h₁ := p.shadow_cost hi S hw
    have h₂ := isum_lo (s:=M) (a:=q) (w:=fun z => w*shadow A S z.1 z.2)
      fun i h => le_of_lt (hp i h)
    rw [← mul_sum] at h₂
    rw [he] at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 10^6*w^2*q*q by positivity)
    have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ w^4*q^2 by positivity)
    have hw₁ : w^3*q^4 ≤ w^4*q^4 := by
      linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ w^3*q^4 by positivity)]
    have hw₂ : w^2*q^4 ≤ w^3*q^4 := by
      linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ w^2*q^4 by positivity)]
    linarith only [h₁,h₃,hc,hw₁,hw₂,show 0 < w^4*q^4 by positivity]
  obtain ⟨B,hB,h⟩ := cover_pairs P (by omega : 0 ≤ z) ht
  refine ⟨B,?_,fun i hi j hj => le_of_not_gt (h i hi j hj)⟩
  unfold z at hB
  linarith only [hB]

lemma tag_row : ∑ i, pressure A i ≤ 10*q^2 := by
  have h := p.tag_bound
  rw [Fintype.sum_prod_type] at h
  exact h

lemma pressure_screen {w : ℤ} (hw : 1 ≤ w) :
    ∃ B : Finset X, (#B:ℤ) ≤ 10*w*q ∧ ∀ i ∉ B, w*pressure A i ≤ q := by
  let B := univ.filter fun i => q < w*pressure A i
  have tw : 0 < w := by omega
  have h := cost_of_set (s:=B) (fun i => mul_nonneg tw.le (pressure_nn A i))
    (fun _ hi => (mem_filter.mp hi).2.le)
  rw [← mul_sum] at h
  refine ⟨B,?_,fun i hi => by simpa [B] using hi⟩
  apply (mul_le_mul_iff_left₀ p.pos).mp
  linarith only [h,mul_le_mul_of_nonneg_left p.tag_row tw.le]

lemma pressure_huge (a : ℤ) :
    a*(#(univ.filter (fun i => a < pressure A i)):ℤ) ≤ 10*q^2 := by
  rw [mul_comm]
  apply le_trans _ p.tag_row
  exact cost_of_set (pressure_nn A) (fun i hi => (mem_filter.mp hi).2.le)

lemma few_defect_neighbors {w : ℤ} (hw : 1 ≤ w) :
    ∃ B : Finset X, (#B:ℤ) ≤ 10^5*w*q ∧ ∀ i ∉ B, w*touch A (defects q A) i ≤ q := by
  let B := univ.filter fun i => q < w*touch A (defects q A) i
  have tw : 0 < w := by omega
  have h := cost_of_set (s:=B) (fun i => mul_nonneg tw.le (touch_nn A (defects q A) i))
    (fun _ hi => (mem_filter.mp hi).2.le)
  rw [← mul_sum,restrict_linear p.plain] at h
  simp only [inter_univ] at h
  have hh := (isum_hi (s:=defects q A) (fun i _ => p.deg_bound i)).trans
    (mul_le_mul_of_nonneg_right p.gap_places (show 0 ≤ 102*q by have := p.pos; omega))
  refine ⟨B,?_,fun i hi => by simpa [B] using hi⟩
  apply (mul_le_mul_iff_left₀ p.pos).mp
  linarith only [h,mul_le_mul_of_nonneg_left hh tw.le,show 0 ≤ w*q^2 by positivity]

end Candidate

end Full

end
end HMY
