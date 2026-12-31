module

public import HMY.CandInterior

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

def crossCost (q : ℤ) (A : Board X X) : Wt X := fun a b =>
  ∑ y ∈ smooth q A, trim A a y * U A b y

def paid (q : ℤ) (A : Board X X) (i : X) :=
  ∑ y ∈ smooth q A, left A (trim A) i y * left A (U A) i y

namespace Candidate
variable (p : Candidate q A)
include p

lemma cross_unit (a b : X) :
    0 ≤ crossCost q A a b ∧ crossCost q A a b ≤ 2 := by
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (trim_nn A a y) (U_nn A b y)
  apply le_trans _ (trim_cap A a)
  apply le_trans _ (weight_total (trim_nn A a) (smooth q A))
  apply sum_le_sum
  intro y _
  rw [U]
  split
  · rw [mul_one]
  rw [mul_zero]
  exact trim_nn _ _ _

lemma cross_self (a : X) : crossCost q A a a = 0 := by
  apply sum_eq_zero
  intro y _
  unfold trim
  split
  · exact R_U _ _ _
  rw [zero_mul]

lemma cross_total : ∑ a, ∑ b, crossCost q A a b ≤ 4*(Fintype.card X:ℤ) := by
  have he (a : X) : ∑ b, crossCost q A a b =
      ∑ y ∈ smooth q A, trim A a y * (#(miss A y):ℤ) := by
    unfold crossCost
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp_rw [U_sym A _ y,← mul_sum]
    rw [← hole_row]
    rfl
  simp_rw [he]
  rw [sum_comm]
  have hh (y : X) (hy : y ∈ smooth q A) :
      ∑ a, trim A a y * (#(miss A y):ℤ) ≤ 4 := by
    obtain ⟨_,h₁,h₂⟩ := (mem_filter.mp hy).2
    rw [← sum_mul]
    have hu : ∑ a, trim A a y ≤ errors A y :=
      sum_le_sum fun a _ => (trim_le A a y).trans_eq (flip_R A a y)
    nlinarith [mul_le_mul (hu.trans h₁) h₂ (Int.natCast_nonneg _) (by norm_num)]
  apply le_trans (isum_hi hh)
  have := card_le_univ (smooth q A)
  omega

lemma bilinear (i : X) :
    paid q A i = box A (crossCost q A) i := by
  unfold paid box crossCost left
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [mul_sum]
  rw [sum_comm]

lemma all_paid :
    ∑ i ∈ soft q A, paid q A i ≤ 4*(Fintype.card X:ℤ) + 4*short A := by
  let T := soft q A
  have h (a b : X) : crossCost q A a b * (#((A a ∩ A b) ∩ T):ℤ) ≤
      crossCost q A a b + 2*(R A a b * (#((A a ∩ A b) ∩ T):ℤ)) := by
    by_cases he : a=b
    · subst b; simp [p.cross_self]
    obtain ⟨hl,hu⟩ := p.cross_unit a b
    have hn : (#((A a ∩ A b) ∩ T):ℤ) ≤ R A a b + 1 :=
      (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (R_le he)
    have ht := R_nn A a b
    by_cases hh : (#((A a ∩ A b) ∩ T):ℤ) = 0
    · rw [hh]; omega
    have hv : 1 ≤ (#((A a ∩ A b) ∩ T):ℤ) := by omega
    linarith only [mul_le_mul_of_nonneg_left hn hl,mul_le_mul_of_nonneg_right hu ht,
      mul_le_mul_of_nonneg_left hv ht]
  have h₁ := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => h a b
  simp only [sum_add_distrib,← mul_sum] at h₁
  rw [← p.exchange,← p.exchange] at h₁
  have h₂ := isum_hi (s:=T) (fun i hi => p.sparse_box (mem_filter.mp hi).2.2)
  simp_rw [p.bilinear]
  unfold T at h₁ h₂
  linarith only [h₁,h₂,p.soft_count,p.cross_total]

end Candidate

end Full

end
end HMY
