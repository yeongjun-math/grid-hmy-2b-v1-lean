module

public import HMY.Zeros

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


namespace ResidualTwo
variable (a : ResidualTwo q B)
include a

/-- The self-pair is excluded in each ordered pair of absolute points. -/
lemma second :
    ∑ i, ((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ) =
      (#(loops B):ℤ)*(#(loops B)-1) - ∑ x ∈ loops B, (#(miss B x ∩ loops B):ℤ) := by
  exact OneExtra.loop_second_any a.free a.sym

lemma missing_pairs (z : X) :
    ∑ x ∈ loops B, (#(miss B x ∩ loops B):ℤ) ≤
      4*((#(loops B):ℤ)-loopNbr B z) := by
  let R := loops B \ B z
  have hsmall (x : X) : (#(miss B x ∩ loops B):ℤ) ≤ 2 := by
    exact Int.ofNat_le.mpr (le_trans (card_le_card inter_subset_left) (a.degree_two x).le)
  have ht (x : X) (hx : x ∈ loops B) :
      (#(miss B x ∩ loops B):ℤ) ≤ (#(miss B x ∩ R):ℤ) +
        if x ∈ R then (2:ℤ) else 0 := by
    split
    next => have := hsmall x; omega
    next h =>
      have hzx : x ∈ B z := by by_contra hn; exact h (mem_sdiff.mpr ⟨hx,hn⟩)
      rw [add_zero]
      apply Int.ofNat_le.mpr
      apply card_le_card
      intro y hy
      obtain ⟨hm,hl⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨hm,mem_sdiff.mpr ⟨hl,fun hz => ?_⟩⟩
      exact not_missed ((symm_mem a.sym).mp hzx) ((symm_mem a.sym).mp hz) hm
  have hh := sum_le_sum ht
  rw [sum_add_distrib,inter_swap _ (miss_symmetric B) (loops B) R,← sum_filter,sum_const,nsmul_eq_mul] at hh
  have hr : R ⊆ loops B := sdiff_subset
  have hp := isum_hi (s := R) (fun i _ => hsmall i)
  have hc : #R + loopNbr B z = #(loops B) := card_sdiff_add_card_inter _ _
  simp only [filter_mem_eq_inter,inter_eq_right.mpr hr] at hh
  omega

lemma upper_moment {z : X} (hz : ∀ i, loopNbr B i ≤ loopNbr B z) :
    ∑ i, ((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ) ≤
      ((q+1)*(#(loops B):ℤ) - Fintype.card X + #(unseen B))*(loopNbr B z:ℤ) := by
  have he (i : X) (_ : i ∈ univ) :
      ((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ) ≤
        ((loopNbr B i:ℤ)-1 + if i ∈ unseen B then (1:ℤ) else 0)*(loopNbr B z:ℤ) := by
    by_cases hi : i ∈ unseen B
    · simp only [ite_eq_left hi,mem_unseen.mp hi,Nat.cast_zero]
      ring_nf
      exact le_rfl
    rw [ite_eq_right hi,add_zero]
    rw [mem_unseen] at hi
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hz i)) (by omega)
  have ht := sum_le_sum he
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,loop_total a.reg,
    sum_const,nsmul_eq_mul,card_univ,mul_one,sum_boole,filter_mem_eq_inter,univ_inter] at ht
  exact ht

lemma concentrate (hb : (#(loops B):ℤ) = q-1) :
    (#(unseen B):ℤ) = 2*(q+1) ∧ ∃ z, loops B ⊆ B z := by
  have hq := a.large
  have hs := a.size
  have : Nonempty X := Fintype.card_pos_iff.mp (by nlinarith)
  obtain ⟨z,_,hz⟩ := exists_max_image univ (loopNbr B) univ_nonempty
  have ht := a.upper_moment (z:=z) fun i => hz i (mem_univ i)
  rw [a.second] at ht
  have hu := a.zero_cap.1
  have hm := a.missing_pairs z
  have hc : (loopNbr B z : ℤ) ≤ #(loops B) :=
    Int.ofNat_le.mpr (card_le_card inter_subset_left)
  rw [hs,hb] at ht
  rw [hb] at hm hc
  have he : (loopNbr B z : ℤ) = q-1 := by
    by_contra hn
    have hl : (loopNbr B z : ℤ) ≤ q-2 := by omega
    nlinarith [mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg (loopNbr B z))]
  constructor
  · rw [he] at ht hm
    by_contra hn
    have hu' : (#(unseen B):ℤ) ≤ 2*(q+1)-1 := by omega
    nlinarith
  · refine ⟨z,?_⟩
    have hi : loops B ∩ B z = loops B :=
      eq_of_subset_of_card_le inter_subset_left (by unfold loopNbr at he; omega)
    exact inter_eq_left.mp hi
end ResidualTwo


end
end HMY
