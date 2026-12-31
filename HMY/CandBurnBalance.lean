module

public import HMY.CandEraseRule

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

lemma bridge_gap (h : Jump q r d e) (h' : Jump q r e a₀) :
    (q+1)*tile (bridge A S) S S - area (bridge A S) S S ≤ 1652*r*a₀*q^2 := by
  have hx : tile (bridge A S) S S ≤ 2*q^2 := by
    linarith only [(bridge_bounds p.plain p.clean).1,p.cycles_max,mul_le_mul_of_nonneg_right p.large p.pos.le,p.pos]
  have ht : q*wt (tax A) ≤ a₀*q^2 := by
    linarith only [mul_le_mul_of_nonneg_left p.tax_low p.pos.le,
      mul_le_mul_of_nonneg_left p.scale.le (mul_pos p.dp p.pos).le,
      mul_le_mul_of_nonneg_right (h.after h').strict (sq_nonneg q)]
  linarith only [hx,ht,p.bridge_energy h h',
    mul_le_mul_of_nonneg_left (bridge_mass p.plain p.clean) p.pos.le,
    mul_le_mul_of_nonneg_right h'.late.d1 (sq_nonneg q),
    mul_le_mul_of_nonneg_right p.scale.large (mul_nonneg h'.ep.le (sq_nonneg q)),
    sq_nonneg q]

lemma burn_bounds (h : Jump q r d e) (h' : Jump q r e a₀) :
    q*loss A (extinguish q A S) ≤ tile (bridge A S) S S + 3304*r*a₀*q ∧
    tile (bridge (extinguish q A S) S) S S ≤ 3304*r*a₀*q := by
  have he := sum_le_sum (s:=S) fun _ hi => sum_le_sum (s:=S) fun _ hj =>
    burn_point p.plain p.pos p.clean p.outer hi hj
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at he
  change q^2*tile (erasures q (bridge A S)) S S +
    2*q*tile (bridge (extinguish q A S) S) S S ≤ q*tile (bridge A S) S S +
    2*((q+1)*tile (bridge A S) S S - area (bridge A S) S S) at he
  have hl := mul_le_mul_of_nonneg_left (burn_loss p.plain q S) (sq_nonneg q)
  constructor
  · apply (mul_le_mul_iff_right₀ p.pos).mp
    linarith only [he,hl,p.bridge_gap h h',mul_nonneg p.pos.le
      (tile_nn (bridge_nn (extinguish q A S) S) S S)]
  have ht (i : X) (hi : i ∈ S) (j : X) (hj : j ∈ S) :
      q*bridge (extinguish q A S) S i j ≤ 2*((q+1)*bridge A S i j - (bridge A S i j)^2) := by
    have hm := burn_point p.plain p.pos p.clean p.outer hi hj
    have ha := (bridge_cap p.plain p.clean i hj).trans (p.outer i)
    by_cases hb : q ≤ 2*bridge A S i j
    · have hx : j ∉ extinguish q A S i :=
        fun hc => (in_cull.mp hc).2.1 (mem_burn.mpr ⟨hi,hj,hb⟩)
      rw [bridge_off S hx]
      linarith only [mul_le_mul_of_nonneg_left ha (bridge_nn A S i j)]
    rw [erasures,ite_eq_right hb] at hm
    linarith only [mul_le_mul_of_nonneg_left (show 2*bridge A S i j ≤ q by omega)
      (bridge_nn A S i j),hm,bridge_nn A S i j]
  have hh := sum_le_sum fun _ hi => sum_le_sum (ht _ hi)
  simp only [sum_sub_distrib,← mul_sum] at hh
  change q*tile (bridge (extinguish q A S) S) S S ≤
    2*((q+1)*tile (bridge A S) S S - area (bridge A S) S S) at hh
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [hh,p.bridge_gap h h']

end Settled

end Full

end
end HMY
