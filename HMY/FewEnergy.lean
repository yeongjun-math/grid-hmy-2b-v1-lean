module

public import HMY.FewBase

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

namespace Few
variable (p : Few q e A)
include p


omit p in
lemma nonneg (A : Board X X) (i j : X) : 0 ≤ meetMiss A i j :=
  Int.natCast_nonneg _

lemma meet_le (i j : X) : meetMiss A i j ≤ q+1 :=
  (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.deg_bounds i).2

lemma total_row (i : X) :
    ∑ j, meetMiss A i j ≤ 10*q := by
  have h := load_all (miss A) (ind (A i))
  simp_rw [load_ind,inter_comm (miss A _) (A i)] at h
  rw [miss_symmetric,inc_sum,univ_inter] at h
  unfold meetMiss
  rw [h]
  have := p.miss_set (A i)
  have := p.deg_bounds i
  have := p.small_q
  have := p.base
  omega

lemma row_energy (i : X) :
    ∑ j ∈ univ \ defects q A, (meetMiss A i j)^2 ≤ 101 * e^2 := by
  let L := univ \ defects q A
  have hh (j : X) (hj : j ∈ L) :
      (meetMiss A i j)^2 ≤ 10*meetMiss A i j + e*over2 A j := by
    have hb := p.outside (mem_sdiff.mp hj).2
    have hc : meetMiss A i j ≤ (#(miss A j):ℤ) := Int.ofNat_le.mpr (card_le_card inter_subset_right)
    have ht := p.top j
    have hv := p.en j
    have hx := nonneg A i j
    nlinarith only [hx,hv,mul_le_mul_of_nonneg_right ht hv,
      mul_le_mul_of_nonneg_right (hc.trans hb) hx,
      mul_le_mul_of_nonneg_right (hc.trans hb) hv]
  have he := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  have hb := (weight_total (nonneg A i) L).trans (p.total_row i)
  have hc := mul_le_mul_of_nonneg_left (p.over_set L) (by have := p.base;omega : 0 ≤ e)
  change ∑ j ∈ L, (meetMiss A i j)^2 ≤ _
  linarith only [he,hb,hc,p.root]

lemma col_energy (i : X) : ∑ j, (meetMiss A j i)^2 ≤ 32*q^2 := by
  have h := p.norm (ind (miss A i))
  simp_rw [load_ind,ind_sq,sum_ind] at h
  have hh := p.miss_le i
  unfold meetMiss
  nlinarith only [h,p.pos,Int.natCast_nonneg (#(miss A i)),
    mul_self_le_mul_self (Int.natCast_nonneg _) hh,mul_le_mul_of_nonneg_left hh p.pos.le]

lemma small_product (i : X) :
    ∑ j ∈ univ \ defects q A, meetMiss A i j * meetMiss A j i ≤ 100*e*q := by
  let L := univ \ defects q A
  have h₁ := p.row_energy i
  have h₂ := (weight_total (fun j => sq_nonneg (meetMiss A j i)) L).trans (p.col_energy i)
  have h := (sum_mul_sq_le_sq_mul_sq L (meetMiss A i) (fun j => meetMiss A j i)).trans
    (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h₃ := p.pos
  have h₄ := p.base
  apply cs_root (by positivity)
  exact h.trans (by nlinarith only [sq_nonneg (e*q)])

end Few
end Full

end
end HMY
