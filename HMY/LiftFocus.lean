module

public import HMY.LiftLocalEnergy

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

def leak (q : ℤ) (C : Board X X) : Wt X := fun i j =>
  if 4 * meets q C i j ≤ 3*(q+1) then meets q C i j * meets q C j i else 0

def partners (q : ℤ) (C : Board X X) (i : X) := univ.filter fun j =>
  3*(q+1) < 4*meets q C i j ∧ 3*(q+1) < 4*meets q C j i

def record (q : ℤ) (C : Board X X) : Wt X := fun i => ind (partners q C i)

lemma meet_card (q : ℤ) (C : Board X X) (i j : X) :
    meets q C i j = (#(C i ∩ spots q C j):ℤ) := load_ind C (spots q C j) i
lemma meet_nn (q : ℤ) (C : Board X X) : nn (meets q C) := by
  intro i j; rw [meet_card]; omega
lemma meet_vanish {q : ℤ} (h : j ∉ off (R C)) (i : X) : meets q C i j = 0 :=
  sum_eq_zero fun _ _ => pick_zero q h _
lemma leak_nn (q : ℤ) (C : Board X X) : nn (leak q C) := by
  intro i j
  unfold leak
  split
  · exact mul_nonneg (meet_nn q C i j) (meet_nn q C j i)
  omega
lemma record_sym (q : ℤ) (C : Board X X) : Sym (record q C) := by
  intro i j
  simp [record,ind,partners,and_comm]
lemma record_nn (q : ℤ) (C : Board X X) : nn (record q C) := fun _ _ => ind_nn _ _
lemma record_row (q : ℤ) (C : Board X X) (i : X) :
    row (record q C) i = (#(partners q C i):ℤ) := sum_ind _

namespace Near
variable (p : Near q e C)
include p

lemma meet_le (i j : X) : meets q C i j ≤ q+1 := by
  rw [meet_card,← p.deg i]
  exact Int.ofNat_le.mpr (card_le_card inter_subset_left)

lemma meet_total (i : X) : ∑ j, meets q C i j ≤ 80*(q+1) := by
  change ∑ j, (∑ t ∈ C i, pick q C j t) ≤ _
  rw [sum_comm,mul_comm,← p.deg i]
  exact isum_hi fun t _ => p.pick_cap t

lemma leak_ind (j i : X) :
    4 * ((meets q C j i)^2 * meets q C i j) + (q+1)*leak q C j i ≤
      4*(q+1)*(meets q C j i * meets q C i j) := by
  have h₁ := meet_nn q C j i
  have h₂ := meet_nn q C i j
  have h₃ := p.meet_le j i
  rw [leak]
  split
  next h =>
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg h₁ h₂)]
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg h₁ h₂)]

lemma leakage (j : X) : 4*(∑ i, meets q C j i * meets q C i j) + row (leak q C) j ≤
    4*(q+1)*row (pick q C) j + 128000*(q+1)*ind (off (R C)) j := by
  by_cases h : j ∈ off (R C)
  · have h₁ := p.intersect_square (spots q C j) (meet_nn q C j) (p.meet_total j)
    have h₂ := sum_le_sum (s:=univ) fun i _ => p.leak_ind j i
    simp_rw [← meet_card] at h₁
    simp only [sum_add_distrib,← mul_sum] at h₂
    rw [ind,ite_eq_left h,pick_row,row]
    have hq := p.pos
    apply (mul_le_mul_iff_right₀ (show 0 < q+1 by omega)).mp
    linarith only [h₁,h₂]
  have ht (i : X) : meets q C i j = 0 := meet_vanish h i
  have ha (i : X) : leak q C j i = 0 := by simp [leak,ht]
  simp [row,ht,ha,pick_zero q h,ind,h]

lemma spill : wt (leak q C) ≤ 10^7*e*q^2 := by
  have h := sum_le_sum (s := univ) fun j _ => p.leakage j
  simp only [sum_add_distrib,← mul_sum,sum_ind] at h
  have ht := mul_le_mul_of_nonneg_left p.err_count
    (show 0 ≤ 128000*(q+1) by have := p.pos; positivity)
  have hu := mul_le_mul_of_nonneg_right p.k_lt p.pos.le
  have h₁ := p.reciprocity
  unfold wt at *
  linarith only [h₁,h,ht,hu,p.eq2,sq_nonneg q]

lemma reciprocal_lower (j i : X) :
    meets q C j i * meets q C i j ≤ (q+1)*(record q C j i * meets q C i j) +
      leak q C j i + leak q C i j := by
  have h₁ := meet_nn q C j i
  have h₂ := meet_nn q C i j
  have hn := mul_nonneg h₁ h₂
  by_cases h : i ∈ partners q C j
  · rw [record,ind,ite_eq_left h,one_mul]
    have ht := mul_le_mul_of_nonneg_right (p.meet_le j i) h₂
    linarith only [ht,leak_nn q C j i,leak_nn q C i j]
  rw [record,ind,ite_eq_right h,zero_mul,mul_zero]
  have hm : ¬(3*(q+1) < 4*meets q C j i ∧ 3*(q+1) < 4*meets q C i j) :=
    fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [leak,leak,mul_comm (meets q C i j)]
  split <;> split <;> omega

lemma gathered :
    wt (pick q C) - 10^8*e*q ≤ ∑ j, ∑ i, record q C j i * meets q C i j := by
  have h := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun i _ =>
    p.reciprocal_lower j i
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f := fun j i => leak q C i j)] at h
  have hq := p.pos
  apply (mul_le_mul_iff_right₀ (show 0 < q+1 by omega)).mp
  have h₁ := p.spill
  unfold wt row at h₁
  have he := p.base
  linarith only [h₁,h,p.reciprocity,show 0 ≤ e*q by positivity, show 0 ≤ e*q^2 by positivity]

end Near

end Lift

end
end HMY
