module

public import HMY.CandExpand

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

def mixed (A : Board X X) (x : X) :=
  ∑ y ∈ univ \ A x, stripe (U A) (A x) y * stripe (R A) (A x) y

lemma stripe_U_cap (A : Board X X) (S : Finset X) (i : X) :
    stripe (U A) S i ≤ (#S:ℤ) := by
  have hh := isum_hi (s:=S) (a:=1) fun j _ => (show U A i j ≤ 1 by unfold U; split <;> norm_num)
  simpa [stripe] using hh

lemma mixed_point (A : Board X X) (T : Finset X) (y : X) :
    stripe (U A) T y * stripe (R A) T y ≤ stripe (R A) T y +
      (#T:ℤ) * (max (row (U A) y - 1) 0 + stripe (tax A) T y) := by
  have hh := sum_le_sum (s:=T) fun i _ => tax_self A y i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← stripe,← stripe] at hh
  have he := stripe_U_cap A T y
  have ht := stripe_le (U_nn A) T y
  have hu := stripe_nn (tax_nn A) T y
  by_cases ha : 1 ≤ stripe (U A) T y
  · linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ stripe (U A) T y - 1 by omega),
      mul_le_mul_of_nonneg_right he hu,
      mul_le_mul_of_nonneg_left (show stripe (U A) T y - 1 ≤ max (row (U A) y - 1) 0 by omega)
        (Int.natCast_nonneg #T),hu]
  linarith only [mul_nonneg (Int.natCast_nonneg #T)
      (add_nonneg (le_max_right (row (U A) y-1) 0) hu),
    mul_le_mul_of_nonneg_right (le_of_not_ge ha) (stripe_nn (R_nn A) T y)]

namespace Protected
variable (p : Protected q A S)
include p

lemma row_hole (i : X) :
    row (U A) i ≤ (#S:ℤ) + 102*q + blast A S + tile (line A) S S := by
  have hh := stripe_cut (U A) S i
  have he := stripe_U_cap A S i
  have hc := (outside_blast p.plain p.even p.reg p.clean).2
  have ht := (tile_mono (back_nn A (U_nn A)) (Subset.refl (univ \ S))
    (show {i} ⊆ univ from subset_univ _)).trans hc
  have hs : Sym (back A (U A)) := by
    intro i j
    simp only [back,Pi.sub_apply,U_sym A i j,front_sym p.plain (U_sym A) i j]
  rw [tile_flip hs,tile_single,back,stripe_sub,stripe_front] at ht
  have hz := stripe_U_cap A (A i ∩ (univ \ S)) i
  have hu : (#(A i ∩ (univ \ S)):ℤ) ≤ 102*q :=
    (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.deg_bound i)
  omega

lemma light_mixed (x : X) :
    ∑ y ∈ univ \ S, stripe (U A) (A x) y * stripe (R A) (A x) y ≤
      2*q^2 + 102*q*(blast A S + wt (tax A)) := by
  have hh := sum_le_sum (s:=univ \ S) fun y _ => mixed_point A (A x) y
  rw [sum_add_distrib,← tile,← mul_sum,sum_add_distrib,← tile] at hh
  have h₁ : tile (R A) (univ \ S) (A x) ≤ 2*q^2 := by
    have h₃ := tile_split (R A) (univ \ S) S
    have h₄ := wt_partition (R_sym A) S
    rw [tile_flip (R_sym A) S (univ \ S)] at h₄
    have h₅ : wt (R A) ≤ 2*q^2+2*q-4 := p.total_R
    have h₆ := tile_mono (R_nn A) (Subset.refl (univ \ S)) (subset_univ (A x))
    change _ ≤ ∑ i ∈ univ \ S, row (R A) i at h₆
    linarith only [h₃,h₄,h₅,h₆,p.clean.zero,tile_nn (R_nn A) S S,
      p.pos,mul_le_mul_of_nonneg_right p.large p.pos.le]
  have h₂ := tile_le (tax_nn A) (univ \ S) (A x)
  apply hh.trans
  exact add_le_add h₁ (mul_le_mul (p.deg_bound x) (add_le_add_right h₂ _)
    (add_nonneg (blast_nn A S) (tile_nn (tax_nn A) _ _)) (by have := p.pos; omega))

end Protected

end Full

end
end HMY
