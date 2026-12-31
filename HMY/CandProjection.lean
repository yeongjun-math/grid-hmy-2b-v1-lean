module

public import HMY.CandCenteredIdentity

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

lemma projected (h : Jump q r d e) (h' : Jump q r e a₀) :
    area (block A (univ \ S) (R A)) (univ \ S) S ≤
      (∑ j ∈ S, (col (R A) (univ \ S) j)^2) + a₀*q^2 := by
  let L := univ \ S
  have hh (j : X) (_ : j ∈ S) : col (R A) L j * col (block A L (R A)) L j ≤
      (q+1)*(col (R A) L j)^2 := by
    have ht : col (block A L (R A)) L j ≤ col (block A L (R A)) univ j :=
      weight_total (fun i => block_nn A L (R_nn A) i j) _
    rw [p.col_all] at ht
    unfold L at *
    linarith only [mul_le_mul_of_nonneg_left ht (col_nn (R_nn A) (univ \ S) j)]
  have ht := sum_le_sum hh
  rw [← mul_sum] at ht
  have hu := p.center_up h h'
  rw [center_inner,innerOn] at hu
  simp only [← sq] at hu
  change (q+1)*area (block A L (R A)) L S - _ ≤ _ at hu
  apply (mul_le_mul_iff_right₀ (show 0 < q+1 by have := p.pos; omega)).mp
  unfold L at *
  linarith only [ht,hu,mul_nonneg h'.ep.le (sq_nonneg q)]

lemma CT_limit : area (block A (univ \ S) (R A)) (univ \ S) S ≤ 850*d*q^3 := by
  have hh := sum_le_sum (s:=S) fun j _ => p.gram_limit (R_nn A) j
  rw [sum_add_distrib,← mul_sum,← area_cols,← area_cols] at hh
  have ht := area_mono (subset_univ (univ \ S)) (Subset.refl S) (block A (univ \ S) (R A))
  linarith only [ht,hh,p.colR S (univ \ S),mul_le_mul_of_nonneg_left
    (p.areaR (univ \ S) S) p.pos.le,mul_le_mul_of_nonneg_right p.scale.d1 (pow_pos p.pos 3).le,
    pow_pos p.pos 3]

lemma CT_correlation (h : Jump q r d e) :
    100*innerOn (R A) (block A (univ \ S) (R A)) (univ \ S) S ≤ e*q^2 := by
  apply h.product_cap₂ (i:=1) (by decide)
  apply (innerOn_cs _ _ _ _).trans
  have hh := mul_le_mul (p.areaR (univ \ S) S) p.CT_limit (area_nn _ _ _)
    (show 0 ≤ 4*q^2 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right p.big (mul_pos p.dp (pow_pos p.pos 5)).le,
    mul_pos p.dp (pow_pos p.pos 5)]

end Settled

end Full

end
end HMY
