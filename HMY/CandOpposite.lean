module

public import HMY.CandDeficit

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

lemma left_U (A : Board X X) (i j : X) : left A (U A) i j = (#(miss A j ∩ A i):ℤ) := by
  rw [left_sym (U_sym A),card_inter_sum]; rfl

lemma left_R (A : Board X X) (i j : X) : left A (R A) i j = burden A i j :=
  left_sym (R_sym A) _ _ _

lemma hole_row (A : Board X X) (i : X) : row (U A) i = (#(miss A i):ℤ) := by
  simp [row,U,miss]

namespace Candidate
variable (p : Candidate q A)
include p

lemma comm (i j : X) :
    rot A (R A) i j - rot A (U A) i j =
      if j ∈ A i then 0 else f q A i - f q A j := by
  have h := walk_signed p.plain q i j
  rw [rot,rot,left_R,left_R,left_U,left_U]
  split at h <;> rename_i hm
  · rw [ite_eq_left hm]; omega
  rw [ite_eq_right hm]; omega

lemma comm_zero (hi : f q A i = 0) (hj : f q A j = 0) :
    rot A (R A) i j = rot A (U A) i j := by
  have h := p.comm i j
  simp only [hj,hi,sub_self,ite_self] at h
  exact sub_eq_zero.mp h

lemma opposite (i : X) : box A (R A) i = ∑ j, ((R A i j)^2+R A i j) := by
  let d := fun x => (#(A x):ℤ)
  let n := fun x => (#(A i ∩ A x):ℤ)
  have hc (x : X) : load A (ind (A i)) x = n x := by
    rw [load_ind,inter_comm]
  have h₂ := via_load p.plain (ind (A i))
  simp_rw [hc] at h₂
  have he (a b : X) : (#(A a ∩ A b):ℤ) * (ind (A i) a * ind (A i) b) =
      ind (A i) a * (ind (A i) b * (#(A a ∩ A b):ℤ)) := by ring
  simp_rw [he,← mul_sum,inc_sum,univ_inter] at h₂
  have h₀ (a : X) (ha : a ∈ A i) (b : X) (hb : b ∈ A i) :
      (#(A a ∩ A b):ℤ) = 1 + (if a=b then d a-1 else 0) + R A a b := by
    rw [meet_signed,ite_eq_right (not_missed (p.swap ha) (p.swap hb)),sub_zero]
  have h₁ (a : X) (ha : a ∈ A i) : ∑ b ∈ A i, (#(A a ∩ A b):ℤ) =
      d i + (d a - 1) + ∑ b ∈ A i, R A a b := by
    rw [sum_congr rfl (h₀ a ha),sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      sum_ite_eq,ite_eq_left ha,mul_one]
  rw [sum_congr rfl h₁,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_sub_distrib,sum_const,nsmul_eq_mul] at h₂
  have h₃ : ∑ j, n j = ∑ a ∈ A i, d a := by
    have h := sum_meet A i univ
    simp only [p.sym,inter_univ] at h
    exact h
  have h₄ (j : X) : n j^2 - n j = (R A i j)^2+R A i j +
      if i=j then d i^2-d i else 0 := by
    by_cases e : i=j
    · subst j
      simp [n,d]
    rw [ite_eq_right e,R,ite_eq_right e]
    unfold n
    by_cases ht : 0 < (#(A i ∩ A j):ℤ)
    · rw [max_eq_left (by omega : 0 ≤ (#(A i ∩ A j):ℤ)-1)]
      ring
    rw [show (#(A i ∩ A j):ℤ) = 0 by omega]
    norm_num
  have hh := sum_congr (s₁ := (univ : Finset X)) rfl (fun j _ => h₄ j)
  rw [sum_sub_distrib,h₃,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at hh
  unfold box
  unfold d at *
  linarith only [h₂,hh]

lemma sparse_box (hi : errors A i < 2) : box A (R A) i ≤ 2 := by
  rw [p.opposite]
  have hh (j : X) : (R A i j)^2+R A i j ≤ 2*R A i j := by
    have hu : R A i j ≤ errors A i := nn.row_le (R_nn A) i j
    have hl := R_nn A i j
    rcases (show R A i j = 0 ∨ R A i j = 1 by omega) with e|e <;> rw [e] <;> norm_num
  apply le_trans (sum_le_sum (fun j _ => hh j))
  rw [← mul_sum,← errors]
  omega


lemma exchange (D : Wt X) (S : Finset X) :
    ∑ x ∈ S, box A D x = ∑ a, ∑ b, D a b * (#((A a ∩ A b) ∩ S):ℤ) := by
  have he (x : X) : ind S x * box A D x =
      ∑ a, (load A (D a) x) * (ind (A a) x * ind S x) := by
    simp_rw [mul_comm (load A _ x),mul_assoc,← mul_assoc (ind _ x)]
    have h (a : X) : ind (A a) x = ind (A x) a := by
      simp only [ind,p.adj (i:=x) (j:=a)]
    simp_rw [h,mul_assoc]
    rw [inc_sum,univ_inter,← mul_sum]
    rfl
  have h := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [inc_sum,univ_inter,sum_comm] at h
  rw [h]
  apply sum_congr rfl
  intro a _
  have hh := load_swap A (D a) (fun x => ind (A a) x * ind S x)
  rw [p.sym] at hh
  simp_rw [mul_comm (load A (D a) _)]
  rw [hh]
  apply sum_congr rfl
  intro b _
  have h₁ : load A (fun x => ind (A a) x * ind S x) b =
      (#((A a ∩ A b) ∩ S):ℤ) := by
    unfold load
    rw [inc_sum,inter_comm (A b),inter_comm _ S,card_inter_sum]
    rfl
  rw [h₁]

end Candidate

end Full

end
end HMY
