module

public import HMY.CandBase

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

def defects (q : ℤ) (A : Board X X) := univ.filter fun i => f q A i ≠ 0
lemma gap_nn (q : ℤ) (A : Board X X) (i : X) : 0 ≤ gap q A i := abs_nonneg _

lemma gaps_ident (q : ℤ) (A : Board X X) : gaps q A = plusMass q A + negMass q A := by
  unfold gaps plusMass negMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [gap,abs_eq_max_neg,posW,negW]
  omega

lemma high_count (q : ℤ) (A : Board X X) : (#(high q A):ℤ) ≤ negMass q A := by
  have h := cost_of_set (s := high q A) (a := 1) (neg_nn q A) (fun i hi => by
    have := mem_high.mp hi; unfold negW; omega)
  simpa [negMass] using h

lemma neg_on (q : ℤ) (A : Board X X) :
    ∑ i ∈ high q A, negW q A i = negMass q A := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  have := mt mem_high.mpr hi
  unfold negW; omega

lemma defect_count (q : ℤ) (A : Board X X) : (#(defects q A):ℤ) ≤ gaps q A := by
  have h := cost_of_set (s := defects q A) (a := 1) (gap_nn q A) (fun i hi => by
    have := (mem_filter.mp hi).2; rw [gap,abs_eq_max_neg]; omega)
  simpa [gaps] using h

lemma cp_nn (q : ℤ) (A : Board X X) (i : X) : 0 ≤ cp q A i :=
  sum_nonneg (fun _ _ => pos_nn _ _ _)

lemma max_clamp (q : ℤ) (A : Board X X) (i : X) : cp q A i ≤ plusMass q A :=
  weight_total (pos_nn _ _) _

namespace Candidate
variable (p : Candidate q A)
include p

lemma c_square : ∑ i, (c q A i)^2 ≤ 20*q^3 := by
  simp_rw [sym_degree p.sym]
  have h := p.norm (f q A)
  rw [← deficit] at h
  have hq := p.pos
  have h₁ := (sq_le_sq₀ (show 0 ≤ deficit q A by have := p.low; omega) (by omega)).mpr p.highF
  have h₂ := mul_le_mul_of_nonneg_left p.f_square (show 0 ≤ 4*q by omega)
  have hs : (q+1)^2 ≤ 4*q^2 := by nlinarith [p.large]
  linarith only [h,h₁,h₂,hs,sq_nonneg q,
    mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (sq_nonneg q)]

lemma negative_sum :
    q * negMass q A ≤ (∑ i ∈ high q A, c q A i) + ∑ i ∈ high q A, errors A i := by
  rw [← neg_on,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have he := mem_high.mp hi
  rw [negW,max_eq_left (by omega),mul_neg]
  have := p.signed i
  omega

lemma neg_max : negMass q A ≤ 100*q := by
  by_contra! hn
  let b := negMass q A
  have hq := p.pos
  have h₁ := (weight_total (er_nn A) (high q A)).trans p.total_R
  have h₂ := p.negative_sum
  have h₃ : 0 < b := by unfold b; omega
  have ht : q*b ≤ 2*(∑ i ∈ high q A, c q A i) := by
    unfold b
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hn.le hq.le,hq,sq_nonneg q,mul_le_mul_of_nonneg_right p.large hq.le]
  have he := (sq_le_sq₀ (mul_nonneg hq.le h₃.le)
    ((mul_nonneg hq.le h₃.le).trans ht)).mpr ht
  have hc := cs_on (high q A) (c q A)
  have hu := mul_le_mul (high_count q A) p.c_square
    (sum_nonneg (fun i _ => sq_nonneg (c q A i))) h₃.le
  change 100*q < b at hn
  change _ ≤ b * (20*q^3) at hu
  have hpp : 0 < b * q^2 := by positivity
  linarith only [he,hc,hu,mul_lt_mul_of_pos_right hn hpp,
    show 0 ≤ b*q^3 by positivity]

lemma plus_max : plusMass q A ≤ 102*q := by
  rw [splitMass]
  have := p.neg_max
  have := p.highF
  have := p.pos
  omega

lemma gap_total : gaps q A ≤ 202*q := by
  rw [gaps_ident]
  have := p.plus_max
  have := p.neg_max
  omega

lemma c_bound (i : X) : |c q A i| ≤ 202*q := by
  rw [sym_degree p.sym,load]
  exact ((abs_sum_le_sum_abs _ _).trans (weight_total (gap_nn q A) _)).trans p.gap_total

lemma deg_bound (i : X) : (#(A i):ℤ) ≤ 102*q := by
  have h : negW q A i ≤ negMass q A := single_le_sum
    (f := negW q A) (fun _ _ => neg_nn _ _ _) (mem_univ _)
  rw [deg_f q A i]
  unfold negW at h
  have := p.neg_max
  have := p.pos
  omega

lemma gap_places : (#(defects q A):ℤ) ≤ 202*q := (defect_count q A).trans p.gap_total

lemma weighted_high : ∑ i, cp q A i =
    (q+1)*plusMass q A - ∑ i, (posW q A i)^2 := by
  unfold cp plusMass
  rw [load_all,p.sym,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [deg_f q A i]
  unfold posW
  by_cases h : 0 ≤ f q A i
  · rw [max_eq_left h]
    ring
  rw [max_eq_right (by omega : f q A i ≤ 0)]
  ring

end Candidate

end Full

end
end HMY
