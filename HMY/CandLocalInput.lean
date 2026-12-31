module

public import HMY.CandWindowBound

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

lemma to_local {u v w t : ℤ} (hr : 10^6 ≤ r) (hs : (#S:ℤ) ≤ r*q)
    (hu : 1 ≤ u) (hx : x ∈ centers q A u)
    (ht : 1 ≤ t) (hw : r+10^5*v+t ≤ w)
    (hv : 1000*r^2*(10^8*t)^2 ≤ v) (huv : u ≤ v)
    (pt : Tiny q a₀ A) (h : Window q w a₀)
    (hd : 10^20*d ≤ q) (hq : q ≤ t*d) : Localized q d A x := by
  have h₀ : 1 ≤ v := hu.trans huv
  let J := centers q A v
  let T := hold A S J
  have hj : (#J:ℤ) ≤ w := (p.centers_size h₀).trans (by omega)
  have h₁ : x ∈ J := center_inc huv hx
  have h₂ : f q A x < 0 := by
    by_contra! hn
    have he := (mem_filter.mp hx).2
    rw [negW,max_eq_right (by omega),mul_zero] at he
    exact (not_lt_of_ge he) p.pos
  have hh : 10^6*w*a₀ ≤ d := by
    apply (mul_le_mul_iff_right₀ (show 0 < t by omega)).mp
    linarith only [h.tiny (i:=2) (by decide),hq,
      mul_le_mul_of_nonneg_right (show t ≤ w by omega)
        (show 0 ≤ w*a₀ by have := h.rp; have := h.dp; positivity)]
  have he := p.tail_tiny (u:=v) (T:=S \ J) (z:=10^8*t) (by omega) hr hs hv
    (fun _ hi => (mem_sdiff.mp hi).2)
  change 10^8*t*debt q A S J ≤ q^2 at he
  have hb : 10^8*debt q A S J ≤ d*q := by
    apply (mul_le_mul_iff_right₀ (show 0 < t by omega)).mp
    linarith only [he,mul_le_mul_of_nonneg_right hq p.pos.le]
  have ha := p.debt_transfer (show 0 ≤ 3*a₀ by have := pt.dp; omega) hj pt.max_degree
  have ht₀ : (#T:ℤ) ≤ w*q := p.broader h₀ (by omega) hs
  apply (p.shielded h₀).local_bound h₁ h₂ pt h ht₀ hj hd hh
  unfold J at ha hb
  linarith only [ha,hb]

end Protected

end Full

end
end HMY
