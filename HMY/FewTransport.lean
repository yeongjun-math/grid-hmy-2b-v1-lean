module

public import HMY.FewEnergy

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

namespace Few
variable (p : Few q e A)
include p


lemma per_row (hx : x ∈ A i) (hy : y ∈ miss A i) :
    1 ≤ left A (R A) x y + left A (U A) y x + f q A y := by
  have h : 1 ≤ left A (U A) x y := by
    have hn : U A i y = 1 := by simp [U,hy]
    rw [← hn]
    exact single_le_sum (f:=fun t => U A t y) (fun t _ => U_nn A t y) (p.swap hx)
  have h₁ := p.comm x y
  rw [rot,rot] at h₁
  have := p.fn x
  have := p.fn y
  have := left_nn (R_nn A) A y x
  split at h₁ <;> omega

lemma charge_R (hy : y ∈ miss A i) :
    ∑ x ∈ A i, left A (R A) x y ≤ errors A y * (4*e) := by
  simp_rw [left_sym (R_sym A)]
  change ∑ x ∈ A i, load A (R A y) x ≤ _
  rw [load_sum,p.sym,errors,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases he : j=i
  · subst j
    have hc := (mem_miss.mp hy).2
    rw [flip_R]
    simp [R,hc]
  exact mul_le_mul_of_nonneg_left (p.pair_bound he) (R_nn _ _ _)

lemma transport (i : X) :
    (#(A i):ℤ)*#(miss A i) ≤
      (∑ y ∈ miss A i, errors A y)*(4*e) +
      (∑ z, meetMiss A i z * meetMiss A z i) + 3*#(A i) := by
  have h (y : X) (hy : y ∈ miss A i) :
      (#(A i):ℤ) ≤ errors A y * (4*e) + (∑ x ∈ A i, left A (U A) y x) +
        (#(A i):ℤ)*f q A y := by
    have hh := sum_le_sum (s:=A i) (fun _ hx => p.per_row hx hy)
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
    linarith only [hh,p.charge_R hy]
  have ht := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_mul,
    ← mul_sum,sum_comm (s:=miss A i) (t:=A i)] at ht
  have hs : (∑ x ∈ A i, ∑ y ∈ miss A i, left A (U A) y x) =
      ∑ z, meetMiss A i z * meetMiss A z i := by
    simp_rw [left_sym (U_sym A)]
    change (∑ x ∈ A i, ∑ y ∈ miss A i, load A (U A x) y) = _
    simp_rw [load_sum,p.sym]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← sum_mul]
    simp_rw [U_sym A _ z]
    rw [show ∑ x ∈ A i, U A z x = meetMiss A i z by
      rw [meetMiss,inter_comm,card_inter_sum];rfl]
    rfl
  rw [hs] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left ((weight_total p.fn (miss A i)).trans p.three)
    (Int.natCast_nonneg (#(A i)))]

lemma lower (i : X) :
    q*(#(miss A i):ℤ) ≤
      (∑ j ∈ defects q A, meetMiss A i j * meetMiss A j i) + 200*e*q := by
  have h := p.transport i
  rw [← sum_add_sum_compl (defects q A)] at h
  have hu : ∑ y ∈ miss A i, errors A y ≤ 9*q := by
    have := p.error_set (miss A i)
    have := p.miss_le i
    have := p.small_q
    have := p.pos
    omega
  have he := p.base
  have hq := p.pos
  have hh := p.small_product i
  rw [← compl_eq_univ_sdiff] at hh
  linarith only [h,hh,mul_le_mul_of_nonneg_right hu (show 0 ≤ 4*e by omega),
    mul_le_mul_of_nonneg_right (p.deg_bounds i).1 (Int.natCast_nonneg (#(miss A i))),
    (p.deg_bounds i).2,p.miss_le i,mul_le_mul_of_nonneg_right he hq.le,hq,p.large]

end Few
end Full

end
end HMY
