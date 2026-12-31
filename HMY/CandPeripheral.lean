module

public import HMY.CandExterior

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


namespace Localized
variable (p : Localized q d A x)
include p

lemma raised (i : X) : above A x i ≤ d := by
  have := p.max_R x i; have := p.dp; unfold above; omega

lemma reduce_code (i : X) : meetOff A univ x i ≤ 2+above A x i := by
  have hh := R_above A x i
  rw [repeat_off] at hh
  omega

lemma bound_code (i : X) : meetOff A univ x i ≤ 3*d := by
  have := p.reduce_code i; have := p.raised i; have := p.dp; omega

lemma product_code (i j : X) :
    meetOff A univ x i * meetOff A univ x j ≤ 8*d + above A x i * above A x j := by
  have hh := mul_le_mul (p.reduce_code i) (p.reduce_code j) (meetOff_nn _ _ _ _)
    ((meetOff_nn _ _ _ _).trans (p.reduce_code i))
  linarith only [hh,p.raised i,p.raised j,p.dp]

lemma outer_price : tile (peripheral q A x) (A x) (A x) ≤ 30*d*q^2 := by
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (p.product_code i j) (spill_nn q A i j)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  have hr := rank_one (spill q A) (above A x) (show 0 ≤ 3*q by have := p.pos; omega) p.spill_sq
  unfold peripheral
  rw [p.erase_tile]
  have he := mul_le_mul_of_nonneg_right p.spill_wt (show 0 ≤ 8*d by have := p.dp; omega)
  unfold wt row at he
  linarith only [hh,he,hr,mul_le_mul_of_nonneg_left p.norm_above
    (show 0 ≤ 3*q by have := p.pos; omega),
    mul_le_mul_of_nonneg_right p.dsq p.pos.le,mul_nonneg p.dn.le (sq_nonneg q)]

lemma drift :
    (∑ i ∈ A x, load A (gap q A) i) - gap q A x * (#(A x):ℤ) ≤ 606*d*q := by
  have h := p.erase_count x (gap q A)
  have he (i : X) (hi : i ∈ A x) : ∑ j ∈ (A i).erase x, gap q A j =
      load A (gap q A) i - gap q A x := by
    unfold load
    rw [← add_sum_erase _ _ (p.swap hi)]; ring
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have hh := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (p.bound_code i) (gap_nn q A i)
  rw [← sum_mul,← gaps] at hh
  linarith only [hh,h,mul_le_mul_of_nonneg_right p.gap_total p.dn.le]

end Localized

end Full

end
end HMY
