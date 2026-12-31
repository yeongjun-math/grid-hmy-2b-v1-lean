module

public import HMY.CandGram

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

namespace Roof
variable (p : Roof q A Z)
include p

lemma quartic :
    1000*(∑ i ∈ Z, (touch A Z i)^2)^2 ≤
      (#Z:ℤ) * (2000*(tile (line A) Z Z)^2 + q*∑ i ∈ Z, (touch A Z i)^2) := by
  let v := fun i => ind Z i * touch A Z i
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (ind_nn _ _) (touch_nn _ _ _)
  have h₁ : ∑ i, v i = tile (line A) Z Z := by
    simp_rw [v,inc_sum,univ_inter,tile,stripe_line]
  have h₂ : ∑ i, (v i)^2 = ∑ i ∈ Z, (touch A Z i)^2 := by
    simp_rw [v,mul_pow,ind_sq,inc_sum,univ_inter]
  have h₃ : ∑ i ∈ Z, load A v i = ∑ i ∈ Z, (touch A Z i)^2 := by
    rw [load_sum,p.sym]
    change ∑ i, (ind Z i * touch A Z i) * touch A Z i = _
    simp_rw [mul_assoc,inc_sum,univ_inter,sq]
  have he := p.roof_energy v hv
  rw [h₁,h₂] at he
  have hh := sum_mul_sq_le_sq_mul_sq Z (fun _ => 1) (load A v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,h₃] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (#Z))]

lemma at_least (h : Root q n) : 135*n*q ≤ 100*tile (line A) Z Z := by
  have ha : 0 ≤ tile (line A) Z Z := tile_nn (line_nn A) _ _
  have hp := p.pos
  apply cs_root (by positivity)
  have hv := (sq_le_sq₀ (by positivity) ((show 0 ≤ 1999*q^2 by positivity).trans p.meet)).mpr p.meet
  have hx := mul_le_mul_of_nonneg_left p.cap_sum hp.le
  have ht := mul_le_mul p.size
    (add_le_add_right hx (2000*(tile (line A) Z Z)^2))
    (by exact add_nonneg (by positivity) (mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)))
    (by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,ht,p.quartic,mul_le_mul_of_nonneg_right h.high
    (show 0 ≤ q^3 by positivity),show 0 ≤ q^4 by positivity,
    show 0 ≤ q*tile (line A) Z Z ^ 2 by positivity]

lemma separate (h : Root q n) (ht : T ⊆ Z) :
    110*n*q ≤ 100*n*(#T:ℤ) + 100*tile (line A) (Z \ T) Z + 50*tile (line A) T T := by
  have he := tile_subcut (line A) ht Z
  have hh := tile_spill (line_sym p.plain) (line_nn A) ht
  linarith only [he,hh,p.at_most h T,p.at_least h,tile_nn (line_nn A) T T,mul_pos p.pos (show 0 < n from h.pos)]

end Roof

end Full

end
end HMY
