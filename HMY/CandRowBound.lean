module

public import HMY.CandMoments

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


lemma row_scalar {x a z b c : ℤ} (hn : 0 ≤ x) (ha : 0 ≤ a) (hx : a ≤ x)
    (hz : 0 ≤ z) (hs : x ≤ b+a) (hc : x ≤ 1+z-c) :
    x^2 ≤ 2*(x+b*z+c^2+a^2) := by
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ x-a by omega)
  have he := mul_le_mul_of_nonneg_right (show x-a ≤ b by omega) hz
  linarith only [hh,he,ha,sq_nonneg (2*c+x-a),sq_nonneg (2*a-x),
    mul_nonneg ha (show 0 ≤ 2*x-a by omega),hn]

namespace Settled
variable (p : Settled q r d A S)
include p

lemma row_cap (hi : i ∈ univ \ S) :
    (row (R A) i)^2 ≤ 2*(row (R A) i + (#S:ℤ)*max (row (U A) i-1) 0 +
      (c q A i)^2 + (stripe (above A) S i)^2) := by
  have hc := sum_le_sum (s:=S) fun j _ => R_above A i j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← stripe,← stripe,
    ← (p.outside_rows hi).2] at hc
  have hb : stripe (above A) S i ≤ row (R A) i := by
    rw [(p.outside_rows hi).2]
    apply sum_le_sum; intro j _
    have := R_nn A i j
    unfold above; omega
  apply row_scalar (nn.row_nn (R_nn A) i) (stripe_nn (above_nn A) S i) hb
    (le_max_right _ _) hc
  have := (p.outside_rows hi).1
  omega

lemma R_rows : ∑ i ∈ univ \ S, (row (R A) i)^2 ≤ 6*r*d*q^2 := by
  have hh := sum_le_sum fun _ hi => p.row_cap hi
  simp only [sum_add_distrib,← mul_sum] at hh
  have hc := (weight_total (fun i => sq_nonneg (c q A i)) (univ \ S)).trans p.c_small
  have hr : ∑ i ∈ univ \ S, row (R A) i ≤ 4*q^2 :=
    (tile_R_le _ _ _).trans (p.areaR _ _)
  have hb := mul_le_mul p.width p.shock (blast_nn A S) (mul_nonneg p.rp.le p.pos.le)
  unfold blast at hb
  linarith only [hh,hb,hc,hr,p.excess_sq,
    mul_le_mul_of_nonneg_right p.big (mul_nonneg p.dp.le (sq_nonneg q)),
    mul_le_mul_of_nonneg_right p.scale.d1 (sq_nonneg q),sq_nonneg q]

lemma U_rows : ∑ i ∈ univ \ S, (row (U A) i)^2 ≤ 14*r*d*q^2 := by
  have he (i : X) (hi : i ∈ univ \ S) :
      (row (U A) i)^2 ≤ 2*(row (R A) i)^2 + 2*(c q A i)^2 := by
    rw [(p.outside_rows hi).1]
    linarith only [sq_nonneg (row (R A) i - c q A i)]
  have hh := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hc := (weight_total (fun i => sq_nonneg (c q A i)) (univ \ S)).trans p.c_small
  linarith only [hh,hc,p.R_rows,
    mul_le_mul_of_nonneg_right p.big (mul_nonneg p.dp.le (sq_nonneg q)),
    mul_nonneg p.dp.le (sq_nonneg q)]

lemma L_columns (J : Finset X) :
    (∑ i ∈ univ \ S, (col (R A) J i)^2) ≤ 14*r*d*q^2 ∧
    (∑ i ∈ univ \ S, (col (U A) J i)^2) ≤ 14*r*d*q^2 := by
  have hh (D : Wt X) (h : nn D) (hs : Sym D) :
      ∑ i ∈ univ \ S, (col D J i)^2 ≤ ∑ i ∈ univ \ S, (row D i)^2 := by
    apply sum_le_sum; intro i _
    rw [col_eq hs]
    exact pow_le_pow_left₀ (stripe_nn h J i) (stripe_le h J i) 2
  have hx : 0 < r*d*q^2 := by have := p.rp; have := p.dp; have := p.pos; positivity
  exact ⟨(hh _ (R_nn A) (R_sym A)).trans (by linarith only [p.R_rows,hx]),
    (hh _ (U_nn A) (U_sym A)).trans p.U_rows⟩

end Settled

end Full

end
end HMY
