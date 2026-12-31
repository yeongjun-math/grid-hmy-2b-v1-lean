module

public import HMY.TrioLift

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

def over2 (A : Board X X) (i : X) := max (errors A i-2) 0
def meetMiss (A : Board X X) (i j : X) := (#(A i ∩ miss A j):ℤ)

structure Few (q e : ℤ) (A : Board X X) : Prop extends Candidate q A where
  base : 1 ≤ e
  small : 10^54*e ≤ q
  root : q ≤ e^2
  fn : ∀ x, 0 ≤ f q A x
  three : deficit q A ≤ 3
  surplus : ∑ i, over2 A i ≤ e
  tolerance : (#(squares A):ℤ) ≤ 4*q*(q-1)+e

namespace Few
variable (p : Few q e A)
include p


lemma f_le (i : X) : f q A i ≤ 3 :=
  (single_le_sum (f:=f q A) (fun i _ => p.fn i) (mem_univ i)).trans p.three

lemma deg_bounds (i : X) : q-2 ≤ (#(A i):ℤ) ∧ (#(A i):ℤ) ≤ q+1 := by
  rw [deg_f q];have := p.fn i; have := p.f_le i;omega

lemma few : (#(defects q A):ℤ) ≤ 3 := by
  apply (defect_count q A).trans
  unfold gaps gap
  simp_rw [abs_of_nonneg (p.fn _)]
  exact p.three

lemma c_le (i : X) : 0 ≤ c q A i ∧ c q A i ≤ 3 := by
  rw [c,p.sym]
  exact ⟨sum_nonneg (fun j _ => p.fn j),(weight_total p.fn _).trans p.three⟩

lemma en (i : X) : 0 ≤ over2 A i := le_max_right _ _
lemma er (i : X) : errors A i ≤ 2 + over2 A i := by unfold over2;omega
lemma top (i : X) : over2 A i ≤ e :=
  (single_le_sum (f:=over2 A) (fun i _ => p.en i) (mem_univ _)).trans p.surplus

lemma uniform (i : X) : errors A i ≤ e+2 := by have := p.top i; have := p.er i;omega
lemma small_q : 1000000000*e ≤ q := by have := p.small;have := p.base;omega

lemma pair_bound (h : i ≠ j) : (#(A i ∩ A j):ℤ) ≤ 4*e := by
  have h₁ : R A i j ≤ errors A i := nn.row_le (R_nn A) _ _
  have := R_le (G:=A) h
  have := p.uniform i
  have := p.base
  omega

lemma miss_size (i : X) : q*f q A i ≤ (#(miss A i):ℤ) ∧
    (#(miss A i):ℤ) ≤ q*f q A i + 6*e := by
  rw [p.signed]
  have := p.c_le i
  have := p.uniform i
  have := er_nn A i
  have := p.base
  omega

lemma miss_le (i : X) : (#(miss A i):ℤ) ≤ 4*q := by
  have := p.miss_size i
  have := mul_le_mul_of_nonneg_left (p.f_le i) p.pos.le
  have := p.small_q
  have := p.pos
  omega

lemma over_set (S : Finset X) : ∑ j ∈ S, over2 A j ≤ e :=
  (weight_total p.en S).trans p.surplus

lemma error_set (S : Finset X) : ∑ j ∈ S, errors A j ≤ 2*(#S:ℤ)+e := by
  have h := sum_le_sum (s:=S) fun i _ => p.er i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have := p.over_set S
  omega

lemma miss_set (S : Finset X) :
    ∑ j ∈ S, (#(miss A j):ℤ) ≤ 5*(#S:ℤ)+3*q+e := by
  simp_rw [p.signed,sum_add_distrib,← mul_sum]
  have := p.error_set S
  have := isum_hi (s:=S) fun j _ => (p.c_le j).2
  have := mul_le_mul_of_nonneg_left ((weight_total p.fn S).trans p.three) p.pos.le
  omega

lemma defect_off (h : i ∉ defects q A) : f q A i = 0 := by
  simpa [defects] using h

lemma outside (h : i ∉ defects q A) : (#(miss A i):ℤ) ≤ 5+ over2 A i := by
  rw [p.signed,p.defect_off h]
  have := p.er i
  have := p.c_le i
  omega

end Few
end Full

end
end HMY
