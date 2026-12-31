module

public import HMY.CandColumnMeans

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


lemma tensor_cs (D : Wt X) (L J : Finset X) (u v : X → ℤ) :
    (∑ j ∈ J, v j * ∑ i ∈ L, u i * D i j)^2 ≤
      (∑ j ∈ J, (v j)^2) * (∑ i ∈ L, (u i)^2) * area D L J := by
  have he := matrix_cs J L (fun j i => v j * u i) (tp D)
  simp only [tp,mul_assoc,mul_pow,← mul_sum,← sum_mul] at he
  rw [area_cols,mul_assoc]; exact he

namespace Settled
variable (p : Settled q r d A S)
include p

lemma back_area (J : Finset X) :
    area (back A (U A)) (univ \ S) J ≤ 2*d*q := by
  have he : area (back A (U A)) (univ \ S) J ≤ tile (back A (U A)) (univ \ S) J := by
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    rw [sq]
    exact mul_le_of_le_one_left (back_nn A (U_nn A) i j) ((back_le A (U_nn A) i j).trans (unit_U A i j))
  have ht := he.trans (tile_mono (back_nn A (U_nn A)) (Subset.refl _) (subset_univ J))
  linarith only [ht,(outside_blast p.plain p.even p.reg p.clean).2,p.shock,
    p.internal p.scale p.width,mul_pos p.dp p.pos]

lemma weighted_cs (J : Finset X) (v : X → ℤ)
    (hv : ∑ j ∈ J, (v j)^2 ≤ h) (hd : area D (univ \ S) J ≤ b₀) :
    (∑ j ∈ J, v j * ∑ i ∈ univ \ S, reserve q A S i * D i j)^2 ≤
      h * (10*r^2*q^2) * b₀ := by
  have hh := (weight_total (fun i => sq_nonneg (reserve q A S i)) (univ \ S)).trans p.F_sq
  apply (tensor_cs D (univ \ S) J (reserve q A S) v).trans
  have ht : 0 ≤ h := (sum_nonneg fun _ _ => sq_nonneg _).trans hv
  exact mul_le_mul (mul_le_mul hv hh (sum_nonneg fun _ _ => sq_nonneg _) ht)
    hd (area_nn D _ _) (by positivity)

lemma back_weight :
    ∑ j ∈ S, col (R A) (univ \ S) j *
      (∑ i ∈ univ \ S, reserve q A S i * back A (U A) i j) ≤ 200*r*d*q^3 := by
  have he := p.weighted_cs S (col (R A) (univ \ S)) (p.colR S (univ \ S)) (p.back_area S)
  apply cs_root (by have := p.dp; have := p.pos; have := p.rp; positivity)
  linarith only [he,sq_nonneg (r*d*q^3)]

lemma f_weight (h : Jump q r d e) :
    100*|∑ j ∈ S, f q A j *
      (∑ i ∈ univ \ S, reserve q A S i * R A i j)| ≤ e*q^2 := by
  have hh := (weight_total (fun j => sq_nonneg (f q A j)) S).trans p.energy
  have he := p.weighted_cs S (f q A) hh (p.areaR (univ \ S) S)
  apply h.product_cap₂ (i:=3) (by decide)
  rw [sq_abs]
  have hx : 0 < r^2*d*q^5 := by have := p.rp; have := p.dp; have := p.pos; positivity
  linarith only [he,mul_le_mul_of_nonneg_right p.big hx.le,hx]

end Settled

end Full

end
end HMY
