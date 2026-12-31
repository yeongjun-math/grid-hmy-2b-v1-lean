module

public import HMY.CandReject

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


lemma threshold_column (hs : 0 < h) (v w : X → ℤ) (T : Finset X)
    (hv : ∀ i ∈ T, 0 ≤ v i) (hu : ∀ i ∈ T, v i ≤ w i + d)
    (hb : ∑ i ∈ T, (v i)^2 ≤ b₀) :
    h^2 * (∑ i ∈ T, (v i)^2) ≤ h^2 * (∑ i ∈ T, (w i)^2) +
      2*h^3 * (∑ i ∈ T, v i) + b₀*d^2 := by
  have hv' := sum_nonneg hv
  have hw := sum_nonneg (s:=T) fun i _ => sq_nonneg (w i)
  have h₀ : 0 ≤ b₀ := (sum_nonneg (s:=T) fun i _ => sq_nonneg (v i)).trans hb
  by_cases he : d ≤ h
  · have hh (i : X) (hi : i ∈ T) : (v i)^2 ≤ (w i)^2 + 2*h*v i := by
      linarith only [mul_le_mul_of_nonneg_right ((hu i hi).trans (add_le_add_right he _)) (hv i hi),
        sq_nonneg (v i-w i)]
    have hm := sum_le_sum hh
    rw [sum_add_distrib,← mul_sum] at hm
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg h),mul_nonneg h₀ (sq_nonneg d)]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg h),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (le_of_not_ge he) 2) h₀,
    mul_nonneg (sq_nonneg h) hw,mul_nonneg (pow_pos hs 3).le hv']

lemma threshold_area (hs : 0 < h) {u : X → ℤ} (hd : nn D)
    (hu : ∀ j ∈ S, ∀ i ∈ T, D i j ≤ E i j + u j)
    (hb : ∀ j ∈ S, ∑ i ∈ T, (D i j)^2 ≤ b₀) :
    h^2*area D T S ≤ h^2*area E T S + 2*h^3*tile D T S +
      b₀*∑ j ∈ S, (u j)^2 := by
  have he (j : X) (hj : j ∈ S) := threshold_column hs (fun i => D i j) (fun i => E i j)
    T (fun i _ => hd i j) (hu j hj) (hb j hj)
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    ← area_cols,← area_cols] at hh
  rw [← col_tile]
  exact hh

lemma jump_cube (h : Jump q r d e) (h' : Jump q r e a₀) :
    844*r^3*d*q^2 ≤ a₀^3 := by
  have h₁ := mul_le_mul_of_nonneg_right (h.space (i:=3) (by decide)) h.qp.le
  have h₂ := mul_le_mul_of_nonneg_right h'.reserve h.ep.le
  have h₃ := mul_le_mul_of_nonneg_right h'.strict (sq_nonneg a₀)
  linarith only [h₁,h₂,h₃,pow_pos h'.ep 3]

end Full

end
end HMY
