module

public import HMY.LiftMass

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

def slots (C : Board X X) (i : X) := max (2-errors C i) 0

structure Near (q e : ℤ) (C : Board X X) : Prop extends Tight q C where
  base : 1 ≤ e
  root : q ≤ e^2
  small : 10^40 * e ≤ q
  surplus : ∑ i, max (errors C i - 2) 0 ≤ e
  total : |(∑ i, (2-errors C i)) - 4*q| ≤ e

namespace Near
variable (p : Near q e C)
include p

lemma e_le : e ≤ q := by have := p.base; have := p.small; omega
lemma eq : q ≤ e*q := by nlinarith [p.pos,p.base]
lemma eq2 : q^2 ≤ e*q^2 := by nlinarith [mul_le_mul_of_nonneg_right p.base (sq_nonneg q)]

lemma k_lt : q+1 ≤ 2*q := by have := p.pos; omega

lemma deficit_low : 4*q-e ≤ ∑ i, (2-errors C i) := by
  have := p.total
  rw [abs_le] at this
  omega

lemma deficit_high : ∑ i, (2-errors C i) ≤ 4*q+e := by
  have := p.total
  rw [abs_le] at this
  omega

lemma h_range : 4*q-e ≤ ∑ i, slots C i ∧ ∑ i, slots C i ≤ 4*q+2*e := by
  have he (i : X) : slots C i = (2-errors C i) + max (errors C i - 2) 0 := by
    unfold slots; omega
  simp_rw [he,sum_add_distrib]
  have := p.deficit_low
  have := p.deficit_high
  have := p.surplus
  have : 0 ≤ ∑ i, max (errors C i - 2) 0 := sum_nonneg fun _ _ => le_max_right _ _
  omega

lemma err_count : (#(off (R C)):ℤ) ≤ 5*q := by
  have h := cost_of_set (s := off (R C)) (a := 1)
    (w := fun i => slots C i + max (errors C i-2) 0)
    (fun i => add_nonneg (le_max_right _ _) (le_max_right _ _))
    (by
      intro i hi
      have hh : errors C i ≠ 2 := (mem_filter.mp hi).2
      unfold slots; omega)
  rw [sum_add_distrib] at h
  have := p.surplus
  have := p.h_range.2
  have := p.small
  have := p.base
  omega

lemma err_inside :
    ∑ i ∈ off (R C), (#(C i ∩ off (R C)):ℤ) ≤ 20*e*q := by
  let n := (#(off (R C)):ℤ)
  have hn : n ≤ 5*q := p.err_count
  have hnn : 0 ≤ n := Int.natCast_nonneg _
  have hq := p.pos
  have he := p.base
  have ha : n^2+(q+8)*n ≤ 35*q^2 := by
    have ht : q+8 ≤ 2*q := by have := p.large; omega
    nlinarith [mul_le_mul ht hn hnn (by positivity), (sq_le_sq₀ hnn (by positivity)).mpr hn]
  have hb : n * (n^2+(q+8)*n) ≤ (20*e*q)^2 := by
    have h' := mul_le_mul hn ha (by positivity) (by positivity)
    have ht := mul_le_mul_of_nonneg_right p.root (sq_nonneg q)
    linarith only [h',ht,show 0 ≤ q^3 by positivity]
  exact cs_root (by positivity) ((p.between _ _).trans hb)

lemma r_square : ∑ i, (errors C i)^2 ≤ 4*q^2 + 70*q := by
  have he (i : X) : (errors C i)^2 ≤ 4 + 12*ind (off (R C)) i := by
    have := p.maxR i
    have := er_nn C i
    by_cases hn : errors C i = 2
    · rw [hn]; have := ind_nn (off (R C)) i; omega
    have hm : i ∈ off (R C) := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [ind,ite_eq_left hm]
    nlinarith
  have hh := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,p.order,← mul_sum,sum_ind] at hh
  have := p.err_count
  have := p.large
  omega

lemma deficit_off : ∑ i ∈ off (R C), (2-errors C i) = ∑ i, (2-errors C i) := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  have h : errors C i = 2 := not_off hi
  omega

lemma row_dev (i : X) : |∑ t ∈ C i, (errors C t-2)| ≤ 2*(#(C i ∩ off (R C)):ℤ) := by
  have hh : ∑ t ∈ C i, (errors C t-2) = ∑ t ∈ C i ∩ off (R C), (errors C t-2) := by
    symm
    apply sum_subset inter_subset_left
    intro t ht hn
    have h : errors C t = 2 := not_off (fun he => hn (mem_inter.mpr ⟨ht,he⟩))
    omega
  rw [hh,mul_comm]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply isum_hi
  intro t _
  rw [abs_le]
  have := p.maxR t
  have := er_nn C t
  omega

end Near

end Lift

end
end HMY
