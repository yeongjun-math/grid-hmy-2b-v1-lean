module

public import HMY.CandOutline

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


def edgeErr (q d : ℤ) (A : Board X X) (x i : X) :=
  3*d*gap q A i + smear q A x i + stripe (tax A) (A x) i + 1
def markErr (q d : ℤ) (A : Board X X) (x : X) : Wt X := fun i j =>
  edgeErr q d A x i + edgeErr q d A x j + gap q A i*gap q A j +
    mixCost A x i j + mixCost A x j i + peripheral q A x i j
lemma markErr_nn (hd : 0 ≤ d) (A : Board X X) (x : X) : nn (markErr q d A x) := by
  have he (i : X) : 0 ≤ edgeErr q d A x i :=
    add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by omega) (gap_nn _ _ _)) (smear_nn _ _ _ _))
      (stripe_nn (tax_nn A) _ _)) (by decide)
  intro i j
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (he i) (he j))
    (mul_nonneg (gap_nn _ _ _) (gap_nn _ _ _))) (mixCost_nn _ _ _ _))
    (mixCost_nn _ _ _ _)) (peripheral_nn _ _ _ _ _)

lemma row_extra (A : Board X X) (S : Finset X) (i : X) :
    stripe (R A) S i ≤ linkDegree A S i + stripe (tax A) S i := by
  have h := sum_le_sum (s:=S) fun j _ => (bit_bounds A i j).2
  rw [sum_add_distrib] at h
  exact h

namespace Localized
variable (p : Localized q d A x)
include p

lemma pair_control (hi : i ∈ A x) (hj : j ∈ A x) (he : 0 < R A i j) :
    skip A (A x) i j ≤ markErr q d A x i j := by
  have hn : i ≠ j := (pos_R.mp he).1
  have hh := p.balance_four hn
  rw [p.on_star hi hj hn] at hh
  have ha := mul_le_mul_of_nonneg_left (show 1 ≤ R A i j from he) p.pos.le
  have hb : f q A i * f q A j ≤ gap q A i * gap q A j := by
    rw [gap,gap,← abs_mul]
    exact le_abs_self _
  have hc : (#(A x):ℤ) = q + 1 - f q A x := deg_f _ _ _
  unfold markErr edgeErr
  linarith only [p.surround_lower hi hj,p.debt_lower hi hj hn,hh,p.rise hi,p.rise hj,
    row_extra A (A x) i,row_extra A (A x) j,hc,hb,ha,both_non A (A x) i j]

lemma three_charge : mass3 A (A x) ≤ tile (markErr q d A x) (A x) (A x) := by
  apply sum_le_sum; intro i hi
  apply sum_le_sum; intro j hj
  rw [bit,ind]
  split
  next h => simpa only [one_mul] using (show 1*skip A (A x) i j ≤ _ by
    rw [one_mul]; exact p.pair_control hi hj (in_links.mp h))
  rw [zero_mul]
  exact markErr_nn p.dn.le A x i j

lemma small_edge :
    ∑ i ∈ A x, edgeErr q d A x i ≤ 1300*d*q := by
  unfold edgeErr
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    mul_one,← tile]
  linarith only [(tile_le (tax_nn A) (A x) (A x)).trans p.cost,p.smear_count,p.deg_short,p.dq,
    mul_le_mul_of_nonneg_left ((weight_total (gap_nn q A) (A x)).trans p.gap_total)
      p.dn.le,p.pos]

end Localized

end Full

end
end HMY
