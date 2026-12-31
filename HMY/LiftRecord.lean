module

public import HMY.LiftFocus

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

namespace Near
variable (p : Near q e C)
include p

lemma record_bound (i : X) : row (record q C) i ≤ slots C i := by
  rw [record_row]
  by_contra! h
  have ht := p.keep_hi i
  rw [pick_row] at ht
  have hh : 0 ≤ slots C i ∧ slots C i ≤ 2 := by
    have := er_nn C i
    unfold slots
    omega
  obtain ⟨S,hs,hn⟩ := pick_subset (s := partners q C i) (a := slots C i+1)
    (by omega) (by omega)
  let U := fun j => C j ∩ spots q C i
  have h₁ : (#S:ℤ)*(3*(q+1)) ≤ 4 * ∑ j ∈ S, (#(U j):ℤ) := by
    rw [mul_sum]
    apply isum_lo
    intro j hj
    have hu := (mem_filter.mp (hs hj)).2.2
    rw [meet_card] at hu
    exact hu.le
  have hu : S.biUnion U ⊆ spots q C i := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hj).2
  have h₂ := overlap U S (b := 5) (by norm_num)
    (fun a _ b _ h => le_trans (Int.ofNat_le.mpr (card_le_card
      (inter_subset_inter inter_subset_left inter_subset_left))) (p.code h))
  have h₃ := card_le_card hu
  have hq := p.large
  rw [hn] at h₁ h₂
  rcases (show slots C i = 0 ∨ slots C i = 1 ∨ slots C i = 2 by omega) with he|he|he <;>
    rw [he] at h₁ h₂ ht <;> norm_num at h₁ h₂ ht <;> omega

lemma record_total : 4*q-10^9*e ≤ wt (record q C) ∧ wt (record q C) ≤ 4*q+2*e := by
  have hv := sum_le_sum (s:=univ) fun i _ => p.record_bound i
  refine ⟨?_,hv.trans p.h_range.2⟩
  have hh := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (p.meet_le i j) (record_nn q C j i)
  simp_rw [← sum_mul] at hh
  change _ ≤ wt (record q C) * (q+1) at hh
  apply (mul_le_mul_iff_left₀ (show 0 < q+1 by have := p.pos; omega)).mp
  linarith only [p.gathered,p.keep_low,hh,p.eq,p.base,p.pos]

lemma new_size (i : X) : size (R C + record q C) i ≤ 4 := by
  have hn : nn (R C + record q C) :=
    fun i j => add_nonneg (R_nn C i j) (record_nn q C i j)
  rw [hn.size_eq,row_add]
  change errors C i + _ ≤ _
  have ht := p.record_bound i
  unfold slots at ht
  have := p.maxR i
  omega

lemma new_off : (#(off (R C + record q C)):ℤ) ≤ 10^10*e := by
  have h := cost_of_set (s := off (R C + record q C)) (a := 1)
    (w := fun i => slots C i - row (record q C) i + max (errors C i - 2) 0)
    (fun i => add_nonneg (sub_nonneg.mpr (p.record_bound i)) (le_max_right _ _))
    (by
      intro i hi
      have hm := (mem_filter.mp hi).2
      rw [row_add] at hm
      change errors C i + _ ≠ 2 at hm
      have ht := p.record_bound i
      unfold slots at *
      omega)
  rw [sum_add_distrib,sum_sub_distrib,← wt] at h
  have := p.h_range.2
  have := p.record_total.1
  have := p.surplus
  have := p.base
  omega

lemma rec_cover (i : X) :
    ∑ y, (left C (record q C) y i)^2 ≤ (q+11)*row (record q C) i := by
  have ht (y : X) : left C (record q C) y i = load C (record q C i) y :=
    left_sym (record_sym q C) _ _ _
  have hs (j : X) : (record q C i j)^2 = record q C i j := ind_sq _ _
  have h := p.local_square univ (record_nn q C i)
  simp_rw [inter_univ,p.deg,hs,← sum_mul] at h
  simp_rw [ht]
  have hm := p.record_bound i
  have hn := (record_nn q C).row_nn i
  have hu : slots C i ≤ 2 := by
    unfold slots; have := er_nn C i; omega
  unfold row at *
  nlinarith only [h,mul_nonneg hn (show 0 ≤ 2 - ∑ j, record q C i j by omega)]

lemma rec_agree (i : X) :
    ∑ y, pick q C i y * left C (record q C) y i =
      ∑ j, record q C i j * meets q C j i := by
  have ht (y : X) : left C (record q C) y i = load C (record q C i) y :=
    left_sym (record_sym q C) _ _ _
  have h := load_swap C (record q C i) (pick q C i)
  rw [p.sym] at h
  simp_rw [ht]
  exact h

end Near

end Lift

end
end HMY
