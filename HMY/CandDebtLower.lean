module

public import HMY.CandProfile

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


def mixCost (A : Board X X) (x : X) : Wt X :=
  fun i j => ∑ v ∈ univ \ A x, U A i v * R A j v
lemma mixCost_nn (A : Board X X) (x : X) : nn (mixCost A x) :=
  fun _ _ => sum_nonneg fun _ _ => mul_nonneg (U_nn _ _ _) (R_nn _ _ _)
lemma bit_diag (A : Board X X) (i : X) : bit A i i = 0 := by simp [bit,ind,in_links]
lemma debt_diag (q : ℤ) (A : Board X X) (i : X) : debtMap q A i i = f q A i := by
  simp [debtMap,U]

lemma tile_mixCost (A : Board X X) (x : X) : tile (mixCost A x) (A x) (A x) = mixed A x := by
  simp only [tile,stripe,mixCost,mixed,sum_mul_sum]
  rw [sum_comm (s:=univ \ A x)]
  apply sum_congr rfl; intro i _
  rw [sum_comm (s:=univ \ A x)]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro v _
  rw [U_sym A i v,R_sym A j v]

namespace Localized
variable (p : Localized q d A x)
include p

lemma on_star (hi : i ∈ A x) (hj : j ∈ A x) (hn : i ≠ j) :
    debtMap q A i j = -R A i j := by
  simp [debtMap,hn,U,not_missed (p.swap hi) (p.swap hj)]

lemma signed_inner (hi : i ∈ A x) (hj : j ∈ A x) (hn : i ≠ j) (hv : v ∈ A x) :
    bit A i v * bit A j v ≤ debtMap q A i v * debtMap q A j v +
      (if i=v then 3*d*gap q A i else 0) + (if j=v then 3*d*gap q A j else 0) := by
  have hm : R A i j ≤ 3*d := by have := p.max_R i j; have := p.dp; omega
  by_cases he : i=v
  · subst v
    rw [bit_diag,p.on_star hj hi (Ne.symm hn),debt_diag,ite_eq_left rfl,ite_eq_right (Ne.symm hn),flip_R A j i]
    have ht : f q A i ≤ gap q A i := le_abs_self _
    linarith only [mul_le_mul_of_nonneg_right ht (R_nn A i j),
      mul_le_mul_of_nonneg_right hm (gap_nn q A i)]
  by_cases hf : j=v
  · subst v
    rw [bit_diag,p.on_star hi hj hn,debt_diag,ite_eq_right hn,ite_eq_left rfl]
    have ht : f q A j ≤ gap q A j := le_abs_self _
    linarith only [mul_le_mul_of_nonneg_right ht (R_nn A i j),
      mul_le_mul_of_nonneg_right hm (gap_nn q A j)]
  rw [ite_eq_right he,ite_eq_right hf,add_zero,add_zero,p.on_star hi hv he,p.on_star hj hv hf,neg_mul_neg]
  exact mul_le_mul (bit_bounds _ _ _).1 (bit_bounds _ _ _).1 (bit_nn _ _ _) (R_nn _ _ _)

lemma debt_lower (hi : i ∈ A x) (hj : j ∈ A x) (hn : i ≠ j) :
    (∑ v ∈ A x, bit A i v * bit A j v) ≤ debtInner (debtMap q A) i j +
      3*d*(gap q A i+gap q A j) + mixCost A x i j + mixCost A x j i := by
  have ht := sum_le_sum (s:=A x) fun _ hv => p.signed_inner hi hj hn hv
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left hi,sum_ite_eq,ite_eq_left hj] at ht
  have hh (v : X) (hv : v ∈ univ \ A x) :
      0 ≤ debtMap q A i v * debtMap q A j v + U A i v * R A j v + U A j v * R A i v := by
    have he : i ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hi)
    have hf : j ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hj)
    rw [debtMap,debtMap,ite_eq_right he,ite_eq_right hf]
    linarith only [mul_nonneg (U_nn A i v) (U_nn A j v),mul_nonneg (R_nn A i v) (R_nn A j v)]
  have he := sum_nonneg hh
  rw [sum_add_distrib,sum_add_distrib] at he
  have hn₀ := sum_sdiff (f:=fun v => debtMap q A i v * debtMap q A j v) (subset_univ (A x))
  unfold mixCost debtInner
  linarith only [ht,he,hn₀]

end Localized

end Full

end
end HMY
