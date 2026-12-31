module

public import HMY.LiftOneLoop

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

/-- A graph at the half-way endpoint with the only surviving degree sequence. -/
structure Last (q e : ℤ) (A : Board X X) (s : X) : Prop where
  plain : Plain A
  order : (Fintype.card X : ℤ) = q^2+q+1
  deg : ∀ i, (#(A i):ℤ) = q+1-(if i=s then 1 else 0)
  even : 2 ∣ q
  base : 1 ≤ e
  root : q ≤ e^2
  small : 10^50*e ≤ q
  cycles : (#(squares A):ℤ) ≤ 4*q*(q-1)
  shortfall : ∑ i, slots A i ≤ 4*q+e

namespace Last
variable (p : Last q e A s)
include p

lemma large : 1000 ≤ q := by have := p.base; have := p.small; omega
lemma order_deg : (#(A s):ℤ) = q := by have := p.deg s; simp at this; omega

lemma bounds : (#(repeated A):ℤ) + 4*q+2 ≤ ∑ i, (2 - errors A i) ∧
    ∑ i, (2 - errors A i) ≤ 4*q+e ∧ ∑ i, max (errors A i - 2) 0 ≤ e := by
  have h := p.shortfall
  rw [total_slots] at h
  have ht : 0 ≤ ∑ i, max (errors A i-2) 0 := sum_nonneg fun i _ => le_max_right _ _
  have he := total_def A
  rw [p.order] at he
  have hr := repeats_total p.plain
  have hh := p.cycles
  constructor
  · linarith only [hr,he,hh]
  constructor
  · omega
  linarith only [h,he,hr,hh,Int.natCast_nonneg (#(repeated A))]

lemma at_most (i : X) : errors A i ≤ 2+e := by
  have := (single_le_sum (f := fun j => max (errors A j-2) 0)
    (fun _ _ => le_max_right _ _) (mem_univ i)).trans p.bounds.2.2
  omega

lemma regular : Uniform q (oneLoop A s) := by
  refine ⟨p.large,p.order,?_,loop_sym p.plain s⟩
  intro i
  by_cases h : i=s
  · subst i
    rw [loop_here,card_insert_of_notMem (p.plain.diag s),Nat.cast_add,Nat.cast_one,p.order_deg]
  rw [loop_else A h,p.deg,ite_eq_right h]
  omega

lemma total_col : errors (oneLoop A s) s ≤ 100*e := by
  have h := p.small
  have hl := p.base
  have he := incR_few p.plain s
  rw [incR_sum,p.order_deg] at he
  have ht := p.at_most s
  have hm (i : X) (hi : i ≠ s) : errors (oneLoop A s) i ≤ 3+max (errors A i-2) 0 := by
    have := (incR_range A s i).2
    have := ind_le (A i) s
    rw [incR_other A hi]
    omega
  apply p.regular.one_bound s hl (by omega) (by omega)
  · intro i hi
    have := p.at_most i
    have := hm i hi
    have := er_nn A i
    omega
  · have h' := sum_le_sum (s:=A s) (fun i hi => hm i (p.plain.ne hi))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,p.order_deg] at h'
    have hr := (weight_total (w:=fun i => max (errors A i-2) 0)
      (fun i => le_max_right _ _) (A s)).trans p.bounds.2.2
    rw [loop_here,sum_insert (p.plain.diag s)]
    omega

lemma inc_bounds :
    0 ≤ ∑ i, incR A s i ∧ ∑ i, incR A s i ≤ 100*e :=
  ⟨sum_nonneg (fun i _ => (incR_range A s i).1),
   by rw [incR_sum]; have := p.total_col; have := er_nn A s; omega⟩

lemma surplus_bound : ∑ i, max (errors (oneLoop A s) i-2) 0 ≤ 201*e := by
  have h (i : X) : max (errors (oneLoop A s) i-2) 0 ≤
      max (errors A i-2) 0 + incR A s i + (if i=s then ∑ t, incR A s t else 0) := by
    rw [incR_total]
    have := (incR_range A s i).1
    have := p.inc_bounds.1
    split <;> omega
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at hh
  have := p.inc_bounds.2
  have := p.bounds.2.2
  omega

lemma near : Near q (201*e) (oneLoop A s) := by
  have := p.small
  have := p.base
  refine ⟨p.regular.max_bound (by omega) (by omega) p.surplus_bound,by omega,
    by nlinarith [p.root],by omega,p.surplus_bound,?_⟩
  have he : ∑ i, (2-errors (oneLoop A s) i) =
      (∑ i, (2-errors A i)) - ∑ i, incR A s i - ∑ i, incR A s i := by
    simp_rw [incR_total,sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
    ring
  rw [he,abs_le]
  have := p.inc_bounds
  have := p.bounds
  omega

theorem impossible : False := by
  apply p.near.impossible s p.even (only_loop p.plain s)
  have := p.bounds
  have := p.total_col
  have := new_repeats A s
  have := p.small
  have := p.base
  omega

end Last

end Lift

end
end HMY
