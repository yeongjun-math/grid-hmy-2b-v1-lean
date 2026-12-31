module

public import HMY.CandScaledCost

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


namespace Settled
variable (p : Settled q r d A S)
include p

lemma touch_columns (h : Jump q r d e) (J T : Finset X)
    (D : Wt X) (hs : Sym D) (hd : ∑ i ∈ J, (col D T i)^2 ≤ 840*d*q^3) :
    100*∑ a ∈ J, touch A S a * stripe D T a ≤ e*q^2 := by
  apply h.product_cap₂ (i:=3) (by decide)
  simp_rw [← col_eq hs]
  have hn := (weight_total (fun i => sq_nonneg (touch A S i)) J).trans p.b_sq
  refine (sum_mul_sq_le_sq_mul_sq J (touch A S) (col D T)).trans ?_
  have hh := mul_le_mul hn hd (sum_nonneg fun _ _ => sq_nonneg _)
    (show 0 ≤ 2*r^2*q^2 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right h.big (show 0 ≤ r^2*d*q^5 by have := p.dp; have := p.pos; positivity),
    mul_nonneg (mul_nonneg (sq_nonneg r) p.dp.le) (pow_pos p.pos 5).le]

lemma diagU (h : Jump q r d e) (J T : Finset X) :
    diagonalCost A S (U A) J T ≤ e*q^2 := by
  simp only [diagonalCost,U_sq]
  have hc := p.touch_columns h J T (U A) (U_sym A)
    (by linarith only [p.colU J T,mul_pos p.dp (pow_pos p.pos 3)])
  unfold stripe at hc
  linarith only [hc,mul_pos h.ep (pow_pos p.pos 2)]

lemma diagR (h : Jump q r d e) (J T : Finset X) :
    diagonalCost A S (R A) J T ≤ e*q^2 := by
  have hc := p.touch_columns h J T (R A) (R_sym A) (p.colR J T)
  have hv : diagonalCost A S (R A) J T =
      (∑ i ∈ J, touch A S i * stripe (R A) T i) +
      ∑ i ∈ J, touch A S i * stripe (tax A) T i := by
    simp [diagonalCost,stripe,tax,sum_sub_distrib,mul_sub]
  have hh : ∑ i ∈ J, touch A S i * stripe (tax A) T i ≤ 2*q*wt (tax A) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (tile_le (tax_nn A) J T)
      (by have := p.pos; omega : 0 ≤ 2*q))
    rw [tile,mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (p.touch_le S i) (stripe_nn (tax_nn A) T i)
  linarith only [hc,hv,hh,mul_le_mul_of_nonneg_left p.tax_low p.pos.le,
    mul_le_mul_of_nonneg_left p.scale.le (mul_pos p.dp p.pos).le,
    h.more₂ (i:=0) (by decide),mul_pos h.ep (pow_pos p.pos 2)]

end Settled

end Full

end
end HMY
