module

public import HMY.CandQuarter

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

def fail (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :=
  |groups A S i - q*ind (major A S) i| + row (back A (U A)) i +
    q*|idx q A S i - ind (coreSet q A S) i|

def club (q : ℤ) (A : Board X X) (S : Finset X) :=
  (major A S).filter fun i => 100 * fail q A S i ≤ q

lemma club_major (hi : i ∈ club q A S) : i ∈ major A S := (mem_filter.mp hi).1
lemma club_in (hi : i ∈ club q A S) : i ∈ S := (mem_filter.mp (club_major hi)).1
lemma major_in (hi : i ∈ major A S) : i ∈ S := (mem_filter.mp hi).1
lemma fail_nn (hq : 0 < q) (A : Board X X) (S : Finset X) (i : X) :
    0 ≤ fail q A S i :=
  add_nonneg (add_nonneg (abs_nonneg _) ((back_nn A (U_nn A)).row_nn _))
    (mul_nonneg hq.le (abs_nonneg _))

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma club_terms (hi : i ∈ club q A S) : 99*q ≤ 100*groups A S i ∧
    100*row (back A (U A)) i ≤ q ∧ f q A i = 1 - ind (coreSet q A S) i := by
  have ht := (mem_filter.mp hi).2
  have hh : ind (major A S) i = 1 := by simp [ind,club_major hi]
  rw [fail,hh,mul_one] at ht
  have he := abs_nonneg (groups A S i - q)
  have hn := (back_nn A (U_nn A)).row_nn i
  have hq := mul_nonneg p.pos.le (abs_nonneg (idx q A S i-ind (coreSet q A S) i))
  refine ⟨by linarith only [ht,hn,hq,neg_le_abs (groups A S i - q)],by omega,?_⟩
  by_contra hl
  have hx : 1 ≤ |idx q A S i - ind (coreSet q A S) i| := by
    rw [idx,hh,abs_eq_max_neg]; omega
  linarith only [ht,hn,he,p.pos,mul_le_mul_of_nonneg_left hx p.pos.le]

lemma off_hub_weight :
    ∑ i ∈ S, row (back A (U A)) i ≤ 4*e*q := by
  have hs := tile_split (back A (U A)) S S
  rw [back_sub,back_sub,tile_flip (U_sym A) S (univ \ S),
    tile_flip (front_sym p.plain (U_sym A)) S (univ \ S)] at hs
  have he := p.rare_holes p.step
  rw [back_sub] at he
  linarith only [he,hs,p.first_terms.1,p.reduce,mul_pos p.dp p.pos,
    tile_nn (front_nn A (U_nn A)) S S]

lemma cut_club : (#(major A S \ club q A S):ℤ) ≤ 3000*b₀ := by
  let T := major A S \ club q A S
  have h₁ : T ⊆ S := fun _ hi => major_in (mem_sdiff.mp hi).1
  have he (i : X) (hi : i ∈ T) : q ≤ 100*fail q A S i := by
    apply le_of_not_gt
    intro hh
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hh.le⟩)
  have h₂ := isum_lo he
  rw [← mul_sum] at h₂
  have h₃ := weight_mono (fail_nn p.pos A S) h₁
  have h₄ : ∑ i ∈ S, fail q A S i ≤ 30*b₀*q := by
    simp only [fail,sum_add_distrib,← mul_sum]
    linarith only [p.group_approx,p.off_hub_weight,mul_le_mul_of_nonneg_left p.z_tight p.pos.le,
      p.refine_q,mul_pos p.ep p.pos]
  change (#T:ℤ) ≤ _
  apply (mul_le_mul_iff_left₀ p.pos).mp
  linarith only [h₂,h₃,h₄]

lemma club_size : (#(club q A S):ℤ) ≤ q+3*b₀ := by
  have hh := (abs_le.mp p.many_major).2
  have := card_le_card (show club q A S ⊆ major A S from filter_subset _ _)
  omega

lemma outside_hubs : tile (U A) (S \ club q A S) univ ≤ 4000*b₀*q := by
  let T := S \ club q A S
  have he (i : X) (_ : i ∈ T) : row (U A) i ≤
      |row (U A) i - q*ind (major A S) i| + q*ind (major A S \ club q A S) i := by
    have ht := (mem_sdiff.mp ‹i ∈ T›).2
    have hh : ind (major A S \ club q A S) i = ind (major A S) i := by simp [ind,ht]
    rw [hh]
    linarith only [le_abs_self (row (U A) i - q*ind (major A S) i)]
  have h := sum_le_sum he
  rw [sum_add_distrib,← mul_sum] at h
  have h₁ := (weight_mono (fun i => abs_nonneg (row (U A) i - q*ind (major A S) i))
    (show T ⊆ S from sdiff_subset)).trans p.row_U
  have h₂ := weight_total (ind_nn (major A S \ club q A S)) T
  rw [sum_ind] at h₂
  change ∑ i ∈ T, row (U A) i ≤ _
  linarith only [h,h₁,mul_le_mul_of_nonneg_left (h₂.trans p.cut_club) p.pos.le,mul_pos p.bp p.pos]

end Refined

end Full

end
end HMY
