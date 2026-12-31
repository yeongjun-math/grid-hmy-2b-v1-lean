module

public import HMY.LiftTranspose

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

namespace Tight
variable (p : Tight q C)
include p

lemma local_square (S : Finset X) {w : X → ℤ} (hw : ∀ i, 0 ≤ w i) :
    ∑ x ∈ S, (load C w x)^2 ≤ (∑ a, w a ^ 2 * (#(C a ∩ S):ℤ)) +
      5 * (∑ a, w a)^2 := by
  have he (a b : X) : w a*w b * (#((C a ∩ C b) ∩ S):ℤ) ≤
      (if b = a then w a ^ 2 * (#(C a ∩ S):ℤ) else 0) + 5*(w a*w b) := by
    by_cases h : b = a
    · subst b
      simp only [inter_self,ite_true,sq]
      nlinarith
    rw [ite_eq_right h,zero_add,mul_comm 5]
    have hh : (#((C a ∩ C b) ∩ S):ℤ) ≤ 5 :=
      (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.code (Ne.symm h))
    exact mul_le_mul_of_nonneg_left hh (mul_nonneg (hw a) (hw b))
  rw [p.off_square]
  apply le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ => he a b)
  simp_rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← mul_sum,← sum_mul]
  rw [sq (∑ a, w a)]

lemma intersect_square (S : Finset X) {w : X → ℤ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i ≤ 80*(q+1)) :
    2*(q+1)*(∑ a, w a*(#(C a ∩ S):ℤ)) ≤ (∑ a, w a^2 * (#(C a ∩ S):ℤ)) +
      32000*(q+1)^2 + (#S:ℤ)*(q+1)^2 := by
  have h := sum_nonneg (s := S) fun x _ => sq_nonneg (load C w x-(q+1))
  simp_rw [sub_sq,mul_right_comm (2:ℤ) _ (q+1),sum_add_distrib,
    sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  have hh := load_sum C w S
  rw [p.sym] at hh
  have hm := p.local_square S hw
  have hv := (sq_le_sq₀ (sum_nonneg (s:=univ) (fun i _ => hw i))
    (by have := p.pos; positivity)).mpr ht
  linarith only [h,hm,hv,congrArg (fun z => 2*(q+1)*z) hh]

end Tight

end Lift

end
end HMY
