module

public import HMY.CandMicro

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


namespace Framed
variable (p : Framed q A S J)
include p

lemma local_bound (hx : x ∈ J) (hn : f q A x < 0)
    (pt : Tiny q a₀ A) (h : Window q r a₀) (hs : (#S:ℤ) ≤ r*q)
    (hj : (#J:ℤ) ≤ r) (hd : 10^20*d ≤ q)
    (hw : 10^6*r*a₀ ≤ d)
    (he : 10^8*debt q A S J ≤ d*q + 10^8*(300*r*a₀*q)) :
    Localized q d A x := by
  have hr := h.large
  have hm := mul_le_mul_of_nonneg_right hr h.dp.le
  have ht := mul_le_mul_of_nonneg_left h.d1 h.rp.le
  have ha : a₀ ≤ d := by linarith only [hw,hm,h.dp]
  have hp := p.due h hs hj
  have hb := p.internal h hs
  have hu := p.row_hole x
  have hf := p.control hx hj (show 0 ≤ 3*a₀ by have := h.dp; omega) pt.max_degree
  have hz := mul_le_mul_of_nonneg_right hw p.pos.le
  have h₀ := mul_le_mul_of_nonneg_right ht p.pos.le
  have h₁ := mul_le_mul_of_nonneg_right hm p.pos.le
  have h₂ := mul_le_mul_of_nonneg_right h.d1 p.pos.le
  have h₃ : 10000*(wt (tax A) + remCost A S J + blast A S) ≤ 37*d*q := by
    linarith only [hp,he,hz,h₁,h₂,p.pos,posSq_nn q A]
  refine ⟨pt.increase ha,hd,hn,?_,?_⟩
  · linarith only [hu,hb,h₃,wt_nn (tax_nn A),rem_nn A S J,hs,hz,h₀,h₁,h₂,p.pos]
  linarith only [hf,mul_le_mul_of_nonneg_right h₃ p.pos.le,
    mul_le_mul_of_nonneg_right hz p.pos.le,mul_le_mul_of_nonneg_right h₁ p.pos.le,
    mul_le_mul_of_nonneg_right h₂ p.pos.le,sq_nonneg q]

end Framed

end Full

end
end HMY
