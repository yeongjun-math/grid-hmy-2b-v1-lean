module

public import HMY.CandProducts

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


lemma meet_major (A : Board X X) (J : Finset X) (i j : X) :
    meetOn A J i j ≤ 1 + (if i=j then touch A J i else 0) + R A i j := by
  by_cases h : i=j
  · subst j
    simp [meetOn,touch]
  have ht : meetOn A J i j ≤ (#(A i ∩ A j):ℤ) :=
    Int.ofNat_le.mpr (card_le_card inter_subset_left)
  have := R_le (G:=A) h
  rw [ite_eq_right h]; omega

lemma block_column_bound (g : Plain A) (hd : nn D) (hz : 0 ≤ h)
    (hr : area (R A) S S ≤ h^2) (T : Finset X) (j : X) :
    ∑ i ∈ T, (block A S D i j)^2 ≤ (col D S j)^2 +
      (∑ a ∈ S, touch A T a * (D a j)^2) + h*∑ a ∈ S, (D a j)^2 := by
  have he (a b : X) : meetOn A T a b * (D a j * D b j) ≤
      D a j * D b j + (if a=b then touch A T a * (D a j)^2 else 0) +
      R A a b * (D a j * D b j) := by
    have hh := mul_le_mul_of_nonneg_right (meet_major A T a b) (mul_nonneg (hd a j) (hd b j))
    by_cases e : a=b
    · subst b
      simp only [ite_true] at *
      linarith only [hh]
    rw [ite_eq_right e] at hh ⊢
    linarith only [hh]
  have hh (a : X) (ha : a ∈ S) :
      ∑ b ∈ S, (if a=b then touch A T a * (D a j)^2 else 0) = touch A T a * (D a j)^2 := by
    rw [sum_ite_eq,ite_eq_left ha]
  have hc := sum_le_sum (s:=S) fun a _ => sum_le_sum (s:=S) fun b _ => he a b
  simp only [sum_add_distrib] at hc
  rw [sum_congr rfl hh,← sum_mul_sum,← col,← sq] at hc
  rw [block_energy g]
  exact hc.trans (add_le_add_right (sliced_rank (R A) S (fun a => D a j) hz hr) _)

def diagonalCost (A : Board X X) (T : Finset X) (D : Wt X) (S J : Finset X) :=
  ∑ a ∈ S, touch A T a * ∑ j ∈ J, (D a j)^2

lemma block_bound (g : Plain A) (hd : nn D) (hz : 0 ≤ h)
    (hr : area (R A) S S ≤ h^2) (T J : Finset X) :
    area (block A S D) T J ≤ (∑ j ∈ J, (col D S j)^2) +
      diagonalCost A T D S J + h*area D S J := by
  have hh := sum_le_sum (s:=J) fun j _ => block_column_bound g hd hz hr T j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_comm (s:=J) (t:=S) (f:=fun j a => touch A T a * (D a j)^2)] at hh
  simp_rw [← mul_sum] at hh
  rw [area_cols,area_cols D]
  exact hh

lemma column_budget (D : Wt X) (S J : Finset X) :
    (∑ j ∈ J, (col D S j)^2) ≤ (#S:ℤ)*area D S J := by
  rw [area_cols,mul_sum]
  exact sum_le_sum fun j _ => cs_slice S (fun i => D i j)

lemma diagonal_bound (A : Board X X) (T : Finset X) (D : Wt X) (S J : Finset X)
    (hh : ∀ a ∈ S, touch A T a ≤ h) : diagonalCost A T D S J ≤ h*area D S J := by
  rw [area,mul_sum]
  exact sum_le_sum fun _ ha => mul_le_mul_of_nonneg_right (hh _ ha)
    (sum_nonneg fun _ _ => sq_nonneg _)

end Full

end
end HMY
