module

public import HMY.CandFullColumn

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


/-- Keep the column mean even for very large columns. The factor q+1
gives an integral centered matrix without denominators. -/
def centered (q : ℤ) (A : Board X X) (S : Finset X) : Wt X := fun i j =>
  (q+1)*block A (univ \ S) (R A) i j - col (R A) (univ \ S) j

lemma center_inner (q : ℤ) (A : Board X X) (S T : Finset X) (D : Wt X) :
    innerOn (centered q A S) D (univ \ S) T =
      (q+1)*innerOn (block A (univ \ S) (R A)) D (univ \ S) T -
        ∑ j ∈ T, col (R A) (univ \ S) j * col D (univ \ S) j := by
  unfold innerOn
  simp only [centered,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [col,mul_sum]

namespace Settled
variable (p : Settled q r d A S)
include p

lemma centered_column (j : X) :
    ∑ i, (centered q A S i j)^2 ≤ (q+1)^2*q*∑ a ∈ univ \ S, (R A a j)^2 := by
  let L := univ \ S
  let T := block A L (R A)
  let c := col (R A) L j
  have he (i : X) : (centered q A S i j)^2 =
      (q+1)^2*(T i j)^2 - 2*(q+1)*c*T i j + c^2 := by
    unfold centered c T L; ring
  simp_rw [he]
  have ht : ∑ i, T i j = (q+1)*c := p.col_all (R A) j
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,ht,sum_const,nsmul_eq_mul,card_univ,p.order]
  unfold T c L
  linarith only [mul_le_mul_of_nonneg_left (p.gram_limit (R_nn A) j) (sq_nonneg (q+1)),
    mul_nonneg p.pos.le (sq_nonneg (col (R A) (univ \ S) j))]

lemma centered_total : area (centered q A S) (univ \ S) S ≤ 16*q^5 := by
  have hh := sum_le_sum (s:=S) fun j _ => p.centered_column j
  rw [← mul_sum,← area_cols,← area_cols] at hh
  have he := mul_le_mul_of_nonneg_left (p.areaR (univ \ S) S)
    (mul_nonneg (sq_nonneg (q+1)) p.pos.le)
  have ht : (q+1)^2 ≤ (2*q)^2 := pow_le_pow_left₀ (by have := p.pos; omega)
    (by have := p.pos; omega) 2
  exact (area_mono (subset_univ _) (Subset.refl _) _).trans (hh.trans (by
    linarith only [he,mul_le_mul_of_nonneg_right ht (pow_pos p.pos 3).le]))

lemma small_pair (h : Jump q r d e) (h' : Jump q r e a₀)
    (hc : area D (univ \ S) S ≤ 12*e*q^2) :
    100*|innerOn (centered q A S) D (univ \ S) S| ≤ a₀*q^3 := by
  apply h'.product_cap₃ (i:=1) (by decide)
  rw [sq_abs]
  have hs := mul_le_mul p.centered_total hc (area_nn _ _ _)
    (show 0 ≤ 16*q^5 by have := p.pos; positivity)
  linarith only [hs,innerOn_cs (centered q A S) D (univ \ S) S,
    mul_le_mul_of_nonneg_right h.big (mul_pos h.ep (pow_pos p.pos 7)).le,
    mul_pos h.ep (pow_pos p.pos 7)]

end Settled

end Full

end
end HMY
