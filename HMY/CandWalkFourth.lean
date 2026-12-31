module

public import HMY.CandLocalAll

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


/-- The signed defect Y = qI + J - A². -/
def debtMap (q : ℤ) (A : Board X X) : Wt X :=
  fun i j => (if i=j then f q A i else 0) + U A i j - R A i j
def debtInner (D : Wt X) (i j : X) := ∑ v, D i v * D j v
def surround (A : Board X X) (D : Wt X) (i j : X) := tile D (A i) (A j)

lemma debt_sym (q : ℤ) (A : Board X X) : Sym (debtMap q A) := by
  intro i j; by_cases h : i=j
  · subst j; rfl
  simp only [debtMap,ite_eq_right h,ite_eq_right (Ne.symm h),U_sym A i j,R_sym A i j]

lemma debt_code (q : ℤ) (A : Board X X) (i j : X) :
    debtMap q A i j = (if i=j then q else 0) + 1 - (#(A i ∩ A j):ℤ) := by
  rw [debtMap,line_code,deg_f q A i]; split <;> ring

lemma fourth_walk (g : Plain A) (i j : X) :
    ∑ z, (#(A i ∩ A z):ℤ) * (#(A j ∩ A z):ℤ) =
      ∑ a ∈ A i, ∑ b ∈ A j, (#(A a ∩ A b):ℤ) := by
  simpa only [tile,stripe,meetOn,touch,inter_univ,inter_comm _ (A i),inter_comm _ (A j)]
    using (meetOn_identity g univ (A i) (A j)).symm

lemma surround_value (A : Board X X) (q : ℤ) (i j : X) :
    surround A (debtMap q A) i j = q*(#(A i ∩ A j):ℤ) + (#(A i):ℤ)*(#(A j):ℤ)
      - ∑ a ∈ A i, ∑ b ∈ A j, (#(A a ∩ A b):ℤ) := by
  have hh (a : X) :
      (∑ b ∈ A j, if a=b then q else 0) = q*ind (A j) a := by
    rw [sum_ite_eq]; simp [ind]
  simp only [surround,tile,stripe,debt_code,sum_add_distrib,sum_sub_distrib,hh,← mul_sum,
    sum_const,nsmul_eq_mul]
  rw [show (∑ a ∈ A i, ind (A j) a) = (#(A i ∩ A j):ℤ) from load_ind A (A j) i]
  ring

namespace Candidate
variable (p : Candidate q A)
include p

lemma total_common (q' : ℤ) (i : X) :
    ∑ v, (#(A i ∩ A v):ℤ) = (q'+1)*(#(A i):ℤ)-c q' A i := by
  rw [sum_meet,p.sym,sym_degree p.sym]
  simp only [inter_univ,deg_f q' A,sum_sub_distrib,sum_const,nsmul_eq_mul,load]
  ring

lemma balance_four (h : i ≠ j) :
    debtInner (debtMap q A) i j + surround A (debtMap q A) i j =
      q * debtMap q A i j + f q A i * f q A j + c q A i + c q A j := by
  have he (v : X) :
      debtMap q A i v * debtMap q A j v =
      (#(A i ∩ A v):ℤ) * (#(A j ∩ A v):ℤ) -
      (#(A i ∩ A v):ℤ) - (#(A j ∩ A v):ℤ) + 1 +
      (if i=v then q*(1-(#(A i ∩ A j):ℤ)) else 0) +
      (if j=v then q*(1-(#(A i ∩ A j):ℤ)) else 0) := by
    rw [debt_code,debt_code]
    by_cases hi : i=v
    · subst v
      simp only [ite_true,ite_eq_right (Ne.symm h),inter_comm (A j) (A i)]
      ring
    by_cases hj : j=v
    · subst v
      simp only [ite_true,ite_eq_right h]
      ring
    simp only [ite_eq_right hi,ite_eq_right hj]; ring
  unfold debtInner
  simp only [he,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    sum_ite_eq,ite_eq_left (mem_univ _)]
  rw [p.order,fourth_walk p.plain,p.total_common q i,p.total_common q j,
    surround_value,debt_code,ite_eq_right h,deg_f q A i,deg_f q A j]
  ring

end Candidate

end Full

end
end HMY
