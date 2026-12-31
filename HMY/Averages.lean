module

public import HMY.Turns
public import Mathlib.Tactic.Module

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

namespace Turn
variable {D : Board X X} (s : Turn D)

def evenSum : QM X := ∑ i ∈ range (orderOf s.T), s.lag (2*i)
def oddSum : QM X := ∑ i ∈ range (orderOf s.T), s.lag (2*i+1)

lemma even_shift :
    ∑ i ∈ range (orderOf s.T), s.lag (2*i+2) = s.evenSum := by
  let F := fun i => s.lag (2*i)
  have h := (sum_range_succ' F (orderOf s.T)).symm.trans (sum_range_succ F _)
  have he : F (orderOf s.T) = F 0 := by simpa [F] using s.period.2.1
  rw [he] at h
  simpa [F,mul_add,evenSum] using add_right_cancel h

lemma odd_shift :
    ∑ i ∈ range (orderOf s.T), s.lag (2*i+1+2) = s.oddSum := by
  let F := fun i => s.lag (2*i+1)
  have h := (sum_range_succ' F (orderOf s.T)).symm.trans (sum_range_succ F _)
  have he : F (orderOf s.T) = F 0 := by simpa [F] using s.period.2.2
  rw [he] at h
  simpa [F,mul_add,oddSum] using add_right_cancel h

lemma odd_adj : s.oddSum * adj D = s.evenSum + s.evenSum := by
  unfold oddSum
  rw [Matrix.sum_mul]
  simp_rw [lag_step]
  rw [sum_add_distrib,even_shift]
  rfl

lemma even_adj : s.evenSum * adj D = s.oddSum + s.oddSum := by
  rw [← even_shift,Matrix.sum_mul]
  have h (i : ℕ) : s.lag (2*i+2)*adj D = s.lag (2*i+1)+s.lag (2*i+1+2) :=
    lag_step s (2*i+1)
  simp_rw [h]
  rw [sum_add_distrib,odd_shift]
  rfl

lemma sum_commutes {M : QM X} (hc : M*adj D=adj D*M) :
    M * s.evenSum = s.evenSum * M ∧ M * s.oddSum = s.oddSum * M := by
  simp only [evenSum,oddSum,Matrix.sum_mul,Matrix.mul_sum,s.commute M hc,and_self]

variable {M : QM X} {a : ℚ}

lemma lag_eigen (ha : a*a=1) (he : M*adj D=(2*a) • M) (i : ℕ) :
    M*s.lag (2*i) = (2:ℚ) • M ∧ M*s.lag (2*i+1) = (2*a) • M := by
  induction i with
  | zero =>
    rw [mul_zero,zero_add,lag_zero,lag_one,Matrix.mul_smul,Matrix.mul_one,he]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    have heven : M * s.lag (2*i+2) = (2:ℚ) • M := by
      rw [s.lag_two (2*i),Matrix.mul_sub,← Matrix.mul_assoc,ih.2,ih.1,
          Matrix.smul_mul,he,smul_smul]
      rw [show 2*a*(2*a) = 4 by nlinarith]
      module
    refine ⟨heven,?_⟩
    rw [s.lag_two (2*i+1),Matrix.mul_sub,← Matrix.mul_assoc,heven,ih.2,
        Matrix.smul_mul,he]
    module

lemma sum_eigen (ha : a*a=1) (he : M*adj D=(2*a) • M) :
    M*s.evenSum = ((orderOf s.T:ℚ)*2) • M ∧
    M*s.oddSum = ((orderOf s.T:ℚ)*(2*a)) • M := by
  have he₀ (i : ℕ) := (s.lag_eigen ha he i).1
  have he₁ (i : ℕ) := (s.lag_eigen ha he i).2
  constructor
  · simp only [evenSum,Matrix.mul_sum,he₀,sum_const,card_range]
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul]
  · simp only [oddSum,Matrix.mul_sum,he₁,sum_const,card_range]
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul]

/-- Projection onto the constant (a = 1) or alternating (a = -1) sector. -/
def proj (a : ℚ) : QM X :=
  (4*(orderOf s.T:ℚ))⁻¹ • (s.evenSum + a • s.oddSum)

lemma proj_adj (ha : a*a=1) : s.proj a * adj D = (2*a) • s.proj a := by
  have hh : s.evenSum * adj D + a • (s.oddSum * adj D) =
      (2*a) • (s.evenSum + a • s.oddSum) := by
    rw [odd_adj,even_adj,smul_add,smul_add,smul_smul,mul_assoc,ha]
    module
  unfold proj
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,hh,smul_comm]

lemma proj_mul (ha : a*a=1) (he : M*adj D=(2*a) • M) (b : ℚ) :
    M*s.proj b = ((1+b*a)/2) • M := by
  obtain ⟨hu,hv⟩ := s.sum_eigen ha he
  have ht : (orderOf s.T:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt s.period.1)
  rw [proj,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,hu,hv,smul_smul b,
      ← add_smul,smul_smul]
  congr 1
  field_simp
  ring

lemma proj_square (ha : a*a=1) : s.proj a * s.proj a = s.proj a := by
  rw [s.proj_mul ha (s.proj_adj ha),ha]
  norm_num

lemma proj_commute (hc : M*adj D=adj D*M) (a : ℚ) : s.proj a*M=M*s.proj a := by
  obtain ⟨hu,hv⟩ := s.sum_commutes hc
  rw [proj,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add,
      Matrix.mul_smul,hu,hv]

lemma proj_delta :
    s.oddSum = (2*(orderOf s.T:ℚ)) • (s.proj 1 - s.proj (-1)) := by
  have ht : (orderOf s.T:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt s.period.1)
  unfold proj
  rw [← smul_sub, smul_smul,show (2*(orderOf s.T:ℚ))*(4*(orderOf s.T:ℚ))⁻¹ = 1/2 by
        field_simp; ring]
  module

end Turn

end
end HMY
