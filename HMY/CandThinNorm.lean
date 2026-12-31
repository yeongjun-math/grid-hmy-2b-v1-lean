module

public import HMY.CandEligible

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

namespace Cut
variable (p : Cut q A S)
include p

lemma thin_norm (ht : T ⊆ univ \ S) :
    ∑ x, (touch A T x)^2 ≤ (#T:ℤ)^2 + (q+1)*(#T:ℤ) := by
  have he (x : X) (hx : x ∈ T) (y : X) (_ : y ∈ T) :
      (#(A x ∩ A y):ℤ) ≤ 1 + (if x = y then q else 0) + R A x y := by
    rw [line_code,p.full_deg (ht hx),add_sub_cancel_right]
    have := U_nn A x y
    omega
  have hh := sum_le_sum fun x hx => sum_le_sum (he x hx)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq] at hh
  have hs : ∑ x ∈ T, (if x ∈ T then q else 0) = (#T:ℤ)*q := by
    simp [sum_ite_mem]
  have ht' := isum_hi (s:=T) (p.thin.mono (R_nn A) ht)
  rw [restrict_sq p.plain]
  simp only [inter_univ]
  linarith only [hh,hs,ht']

lemma thin_sum (ht : T ⊆ univ \ S) :
    ∑ x, touch A T x = (#T:ℤ)*(q+1) := by
  rw [restrict_linear p.plain]
  simp only [inter_univ]
  rw [sum_congr rfl (fun i hi => p.full_deg (ht hi)),sum_const,nsmul_eq_mul]

lemma thin_center (ht : T ⊆ univ \ S) :
    ∑ x, ((#T:ℤ) - q*touch A T x)^2 ≤ q^2*(q+1)*(#T:ℤ) := by
  have he (x : X) : ((#T:ℤ)-q*touch A T x)^2 =
      (#T:ℤ)^2 - 2*q*(#T:ℤ)*touch A T x + q^2*(touch A T x)^2 := by ring
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,p.order,p.thin_sum ht]
  linarith only [mul_le_mul_of_nonneg_left (p.thin_norm ht) (sq_nonneg q),
    mul_le_mul_of_nonneg_right (show 1 ≤ q from p.pos) (sq_nonneg (#T:ℤ))]

lemma thin_bound (ht : T ⊆ univ \ S) (hl : #L = #T)
    (hm : tile (line A) L T ≤ (#T:ℤ)) (hn : Root q n) :
    (#T:ℤ) ≤ q*(n+2) := by
  have hh := cs_on L (fun x => (#T:ℤ)-q*touch A T x)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hl,← mul_sum] at hh
  have h := hh.trans (mul_le_mul_of_nonneg_left (p.thin_center ht) (Int.natCast_nonneg _))
  have hq := p.pos
  have hp := hn.pos
  have hu : (#T:ℤ)*(#T:ℤ)-q*(∑ x ∈ L, touch A T x) ≤ (#T:ℤ)*q*(n+1) := by
    apply cs_root (by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hn.low (show 0 ≤ (#T:ℤ)^2*q^2 by positivity),
      show 0 ≤ (#T:ℤ)^2*q^2*n by positivity]
  simp_rw [tile,stripe_line] at hm
  by_cases he : 0 < (#T:ℤ)
  · apply (mul_le_mul_iff_left₀ he).mp
    linarith only [hu,mul_le_mul_of_nonneg_left hm hq.le]
  exact le_trans (le_of_not_gt he) (by positivity)

end Cut

end Full

end
end HMY
