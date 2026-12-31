module

public import HMY.CandClique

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

lemma group_count (T : Finset X) :
    ∑ i ∈ T, groups A S i = ∑ x ∈ clean A S, ind T (hub A x) := by
  have h (i : X) : groups A S i = ∑ x ∈ clean A S, if hub A x = i then (1:ℤ) else 0 :=
    by simp [groups,bunch]
  simp_rw [h]
  rw [sum_comm]
  simp [sum_ite_eq,ind]

lemma group_load :
    ∑ i ∈ clean A S, |touch A (major A S) i-1| ≤ 7*(#S:ℤ) := by
  have hh (i : X) (hi : i ∈ clean A S) : |touch A (major A S) i-1| ≤
      touch A (major A S) i + 1 - 2*ind (major A S) (hub A i) := by
    have he := touch_nn A (major A S) i
    rw [abs_eq_max_neg,ind]
    split
    next ha =>
      have hm : 0 < touch A (major A S) i :=
        Int.natCast_pos.mpr (card_pos.mpr ⟨_,mem_inter.mpr ⟨p.clean_hub hi,ha⟩⟩)
      omega
    omega
  have h := sum_le_sum hh
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← p.group_count,sum_const,nsmul_eq_mul,
    mul_one,restrict_linear p.plain] at h
  have hg := sum_le_sum (s:=major A S) fun i hi => p.group_tight hi
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hg
  have ht := sum_sdiff (f:=groups A S) (show major A S ⊆ S from filter_subset _ _)
  rw [p.group_total] at ht
  have hb : (#(major A S):ℤ) ≤ #S := Int.ofNat_le.mpr (card_le_card (filter_subset _ _))
  unfold touch at *
  linarith only [h,hg,ht,hb,p.minor_bound]

lemma diff_zero (hi : i ∉ S) :
    idx q A S i - ind (coreSet q A S) i = 0 := by
  have h := p.complete (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  simp [idx,ind,major,coreSet,hi,h]

lemma clean_major (hi : i ∈ clean A S) :
    touch A (major A S) i - touch A (coreSet q A S) i =
      load A (fun j => idx q A S j - ind (coreSet q A S) j) i := by
  have hh := p.c_clean hi
  rw [sym_degree p.sym] at hh
  unfold idx load
  rw [sum_sub_distrib,sum_sub_distrib,← load,← load,← load,load_ind,load_ind,hh,sub_zero]
  rfl

lemma clean_dist :
    ∑ i ∈ clean A S, |touch A (coreSet q A S) i-1| ≤
      7*(#S:ℤ) + 102*q*∑ i ∈ S, |idx q A S i - ind (coreSet q A S) i| := by
  let g := fun i => idx q A S i - ind (coreSet q A S) i
  let a := fun i => |g i|
  have hh (i : X) (hi : i ∈ clean A S) : |touch A (coreSet q A S) i-1| ≤
      |touch A (major A S) i-1| + load A a i := by
    have ht : |touch A (major A S) i - touch A (coreSet q A S) i| ≤ load A a i := by
      rw [p.clean_major hi]; exact abs_sum_le_sum_abs _ _
    simp only [abs_eq_max_neg] at *
    omega
  have he := sum_le_sum hh
  rw [sum_add_distrib] at he
  have hu := weight_total (fun i => show 0 ≤ load A a i from sum_nonneg fun _ _ => abs_nonneg _)
    (clean A S)
  rw [load_all,p.sym] at hu
  have hz := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (p.deg_bound i) (abs_nonneg (g i))
  rw [← sum_mul,← tile_ss S (w:=a) (by intro i hi; simp [a,g,p.diff_zero hi])] at hz
  unfold a g at *
  linarith only [hu,hz,he,p.group_load]

end Holes

end Full

end
end HMY
