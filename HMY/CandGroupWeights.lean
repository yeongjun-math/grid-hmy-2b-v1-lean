module

public import HMY.CandGroups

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
variable {d e r n b₀ a₀ c₀ : ℤ} {Z I K S₀ T₀ L₀ W₁ : Finset X}
set_option exponentiation.threshold 10000

namespace Holes
variable (p : Holes q A S)
include p

lemma group_total : ∑ i ∈ S, groups A S i = (#(clean A S):ℤ) := by
  have he (i : X) : groups A S i = ∑ x ∈ clean A S, if hub A x = i then (1:ℤ) else 0 := by
    simp [groups,bunch]
  simp_rw [he]
  rw [sum_comm]
  have hh (x : X) (hx : x ∈ clean A S) :
      (∑ i ∈ S, if hub A x = i then (1:ℤ) else 0) = 1 := by
    rw [sum_ite_eq,ite_eq_left (p.in_hubs hx)]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one]

lemma group_deg (i : X) : groups A S i ≤ (#(A i):ℤ) :=
  Int.ofNat_le.mpr (card_le_card (show bunch A S i ⊆ A i from fun _ hx => p.group_adj hx))

lemma group_row (i : X) : groups A S i ≤ row (U A) i := by
  have h (x : X) (hx : x ∈ bunch A S i) : 1 ≤ U A i x := by
    obtain ⟨hc,hh⟩ := mem_filter.mp hx
    rw [U_sym A i x,← hh,hub_unit hc]
  simpa [groups,row] using cost_of_set (U_nn A i) h

lemma group_error (i : X) (hi : i ∈ S) : |groups A S i - q*ind (major A S) i| ≤
    6 + gap q A i + touch A (univ \ clean A S) i := by
    have ht := touch_split A (clean A S) i
    have hd := p.group_deg i
    rw [deg_f q A i] at ht hd
    have hv := touch_nn A (univ \ clean A S) i
    have hn : 0 ≤ groups A S i := Int.natCast_nonneg _
    rw [ind,abs_eq_max_neg,gap,abs_eq_max_neg]
    split
    next he => have := p.group_tight he; omega
    next he =>
      have : ¬7 ≤ groups A S i := fun h => he (mem_filter.mpr ⟨hi,h⟩)
      omega

lemma major_error :
    ∑ i ∈ S, |groups A S i - q*ind (major A S) i| ≤
      6*(#S:ℤ) + 202*q + ∑ i ∈ S, touch A (univ \ clean A S) i := by
  have h := sum_le_sum (fun i hi => p.group_error i hi)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h,(weight_total (gap_nn q A) S).trans p.gap_total]

lemma hub_weight :
    ∑ i ∈ S, |row (U A) i - groups A S i| =
      tile (U A) (univ \ S) S + tile (U A) S S - (#(clean A S):ℤ) := by
  have hh (i : X) : |row (U A) i - groups A S i| = row (U A) i - groups A S i :=
    abs_of_nonneg (sub_nonneg.mpr (p.group_row i))
  simp_rw [hh]
  rw [sum_sub_distrib,p.group_total,← tile_split _ S S,tile_flip (U_sym A) S (univ \ S)]

lemma major_size : |(#(clean A S):ℤ) - q*(#(major A S):ℤ)| ≤
    ∑ i ∈ S, |groups A S i - q*ind (major A S) i| := by
  have h : ∑ i ∈ S, ind (major A S) i = (#(major A S):ℤ) := by
    rw [← sum_ind]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [ind,major,hi]
  have ht := abs_sum_le_sum_abs (fun i => groups A S i - q*ind (major A S) i) S
  rwa [sum_sub_distrib,p.group_total,← mul_sum,h] at ht

lemma minor_bound : ∑ i ∈ S \ major A S, groups A S i ≤ 6*(#S:ℤ) := by
  have hh (i : X) (hi : i ∈ S \ major A S) : groups A S i ≤ 6 := by
    have he : ¬7 ≤ groups A S i := fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    omega
  have := card_le_card (show S \ major A S ⊆ S from sdiff_subset)
  have := isum_hi hh
  omega

end Holes

end Full

end
end HMY
