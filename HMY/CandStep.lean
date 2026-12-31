module

public import HMY.CandTail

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

namespace Protected
variable (p : Protected q A S)
include p

lemma broader {u w : ℤ} (hu : 1 ≤ u) (hw : r+10^5*u ≤ w) (hs : (#S:ℤ) ≤ r*q) :
    (#(hold A S (centers q A u)):ℤ) ≤ w*q := by
  linarith only [p.hold_size S (centers q A u),hs,
    mul_le_mul_of_nonneg_left (p.centers_size hu) p.pos.le,
    mul_le_mul_of_nonneg_right hw p.pos.le,
    mul_pos (show 0 < u by omega) p.pos]

lemma step_charge {u v w t : ℤ} (ht : 1 ≤ t) (hr : 10^6 ≤ r) (hs : (#S:ℤ) ≤ r*q)
    (hu : 1 ≤ u) (hw : r+10^5*u ≤ w) (h₁ : Window q w d) (h₂ : 100*t*d ≤ q)
    (hx : u ≤ v) (hv : 1000*w^2*(100*t)^2 ≤ v)
    (hp : q^2 < t * (wt (tax A) + posSq q A)) :
    q ≤ 100*t*(gainMass q A v - gainMass q A u) := by
  have hj : (#(centers q A u):ℤ) ≤ w := (p.centers_size hu).trans (by omega)
  have he := p.broader hu hw hs
  have H := p.shielded hu
  have ha := H.due h₁ he hj
  have hb := H.tail_cut (u:=u) (v:=v) (z:=100*t) (by omega) h₁.large he hx hv
  have hc := mul_le_mul_of_nonneg_right ha (show 0 ≤ t by omega)
  have hn := mul_nonneg (show 0 ≤ t by omega) (add_nonneg
    (rem_nn A (hold A S (centers q A u)) (centers q A u))
    (blast_nn A (hold A S (centers q A u))))
  have hx := mul_le_mul_of_nonneg_right h₂ p.pos.le
  have hh : 2*q^2 ≤ 100*t*(q+1)*(gainMass q A v - gainMass q A u) := by
    linarith only [hc,hp,hb,hn,hx,sq_nonneg q]
  apply (mul_le_mul_iff_right₀ (show 0 < q+1 by have := p.pos; omega)).mp
  linarith only [hh,mul_le_mul_of_nonneg_right (show 1 ≤ q from p.pos) p.pos.le]

end Protected

end Full

end
end HMY
