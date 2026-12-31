module

public import HMY.TwoObstruction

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

def scarce (D : Wt X) := univ.filter (fun i => row D i ≤ 1)
def Side (A : Board X X) (D : Wt X) := D = R A ∨ D = U A

lemma scarce_nn (D : Wt X) : 0 ≤ (#(scarce D):ℤ) := Int.natCast_nonneg _

lemma scarce_weight (A : Board X X) : short A ≤ 2*(#(scarce (R A)):ℤ) := by
  have he (i : X) : slots A i ≤ 2*ind (scarce (R A)) i := by
    change max (2-errors A i) 0 ≤ 2 * (if i ∈ scarce (R A) then 1 else 0)
    simp only [scarce,mem_filter,mem_univ,true_and]
    change _ ≤ 2 * (if errors A i ≤ 1 then 1 else 0)
    have := er_nn A i
    split <;> omega
  unfold short
  apply le_trans (sum_le_sum fun i _ => he i)
  rw [← mul_sum,sum_ind]

namespace Candidate
variable (p : Candidate q A)
include p

lemma short_U_bound : (∑ i, (f q A i)^2) + (∑ i, max (row (U A) i - 2) 0) ≤
    2*(#(scarce (U A)):ℤ) + 6*q := by
  have he (i : X) : 2 + max (row (U A) i - 2) 0 ≤
      (#(miss A i):ℤ) + 2 * ind (scarce (U A)) i := by
    simp only [ind,scarce,mem_filter,mem_univ,true_and,hole_row]
    split <;> omega
  have h := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,p.order,
    sum_add_distrib,← mul_sum,sum_ind] at h
  linarith only [h,p.simple_budget]

lemma sum_positive :
    q*plusMass q A ≤ 500*q + 2*(#(scarce (U A)):ℤ) + ∑ i ∈ defects q A, |c q A i| := by
  have ht : ∑ i ∈ defects q A, posW q A i = plusMass q A := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have : f q A i = 0 := by simpa [defects] using hi
    simp [posW,this]
  have hh (i : X) (_ : i ∈ defects q A) :
      q * posW q A i ≤ 2 + max (row (U A) i - 2) 0 + |c q A i| := by
    rw [hole_row,posW]
    by_cases h : 0 ≤ f q A i
    · rw [max_eq_left h]
      have := p.signed i
      have := er_nn A i
      have := neg_le_abs (c q A i)
      omega
    rw [max_eq_right (by omega : f q A i ≤ 0),mul_zero]
    have := abs_nonneg (c q A i)
    omega
  have h := sum_le_sum hh
  rw [← mul_sum,ht,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have h₁ := weight_total (fun i => le_max_right (row (U A) i - 2) 0) (defects q A)
  have h₂ : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [p.short_U_bound,h₁,h₂,h,p.gap_places,p.pos]

lemma c_short_U :
    (∑ i ∈ defects q A, |c q A i|)^2 ≤
      8000*q^2*((#(scarce (U A)):ℤ)+q) := by
  have hs := p.norm (f q A)
  rw [← deficit] at hs
  have hq := p.pos
  have h₀ := (sq_le_sq₀ (show 0 ≤ deficit q A by have := p.low; omega) (by omega)).mpr p.highF
  have h₁ : 0 ≤ ∑ i, max (row (U A) i - 2) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h₂ : ∑ i, |c q A i|^2 ≤ 32*q*((#(scarce (U A)):ℤ)+q) := by
    simp_rw [sq_abs,sym_degree p.sym]
    linarith only [hs,h₀,mul_le_mul_of_nonneg_left p.short_U_bound hq.le,
      mul_le_mul_of_nonneg_left h₁ hq.le,show (q+1)^2 ≤ 4*q^2 by nlinarith [p.large],
      sq_nonneg q,show 0 ≤ q*(#(scarce (U A)):ℤ) by positivity]
  apply le_trans (cs_on _ _)
  exact (mul_le_mul p.gap_places h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans (by
      linarith only [show 0 ≤ q^2*((#(scarce (U A)):ℤ)+q) by positivity])


lemma short_from_u :
    short A ≤ 10^6*(q + (#(scarce (U A)):ℤ) + ∑ i ∈ defects q A, |c q A i|) := by
  have hi (i : X) : slots A i ≤ 2 * ind (scarce (U A)) i + q*gap q A i + |c q A i| := by
    have he := p.signed i
    have hg := mul_le_mul_of_nonneg_left (le_abs_self (f q A i)) p.pos.le
    have hc := le_abs_self (c q A i)
    have hn := mul_nonneg p.pos.le (gap_nn q A i)
    have := abs_nonneg (c q A i)
    have := er_nn A i
    simp only [slots,ind,scarce,mem_filter,mem_univ,true_and,hole_row]
    change q * f q A i ≤ q * gap q A i at hg
    split <;> omega
  have h := sum_le_sum (s:=univ) fun i _ => hi i
  rw [← short,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ind,← gaps] at h
  have h₁ : gaps q A ≤ 2*plusMass q A := by
    rw [gaps_ident,splitMass]
    have := p.low
    omega
  have h₂ := mul_le_mul_of_nonneg_left h₁ p.pos.le
  have h₃ : 0 ≤ ∑ i ∈ defects q A, |c q A i| := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,p.c_abs,h₂,p.sum_positive,h₃,p.pos,scarce_nn (U A)]

set_option exponentiation.threshold 10000
lemma scarce_many (hq : 10^450 ≤ q) (hd : Side A D) :
    q^2 ≤ 10^430 * (#(scarce D):ℤ) := by
  have hl := p.far_two
  rcases hd with rfl|rfl
  · linarith only [hl,scarce_weight A,scarce_nn (R A)]
  by_contra! hn
  have hu := p.short_from_u
  have hc := p.c_short_U
  have hq' : 10^450*q ≤ q^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hq p.pos.le
  have hp : q^2 ≤ 10^207 * (∑ i ∈ defects q A, |c q A i|) := by
    linarith only [hl,hn,hu,hq',sq_nonneg q,hq,scarce_nn (U A)]
  have ht := (sq_le_sq₀ (sq_nonneg q) ((sq_nonneg q).trans hp)).mpr hp
  linarith only [ht,hc,mul_lt_mul_of_pos_left hn (pow_pos p.pos 2),
    mul_le_mul_of_nonneg_left hq' (sq_nonneg q),sq_nonneg (q^2)]

end Candidate

end Full

end
end HMY
