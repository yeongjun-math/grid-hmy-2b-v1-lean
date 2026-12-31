module

public import HMY.CandMixedRow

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

structure Tiny (q d : ℤ) (A : Board X X) : Prop extends Candidate q A where
  dp : 1 ≤ d
  tiny : wt (tax A) + posSq q A ≤ d^2

structure Localized (q d : ℤ) (A : Board X X) (x : X) : Prop extends Tiny q d A where
  bulk : 10^20*d ≤ q
  high : f q A x < 0
  rare : row (U A) x ≤ d*q
  mix : mixed A x ≤ d*q^2

lemma one_wt (h : nn D) (i j : X) : D i j ≤ wt D :=
  (h.row_le i j).trans (single_le_sum (f:=row D) (fun _ _ => h.row_nn _) (mem_univ _))

namespace Tiny
variable (p : Tiny q d A)
include p

lemma tax_low : wt (tax A) ≤ d^2 := (le_add_of_nonneg_right (posSq_nn q A)).trans p.tiny
lemma pos_low : posSq q A ≤ d^2 := (le_add_of_nonneg_left (wt_nn (tax_nn A))).trans p.tiny

lemma max_R (i j : X) : R A i j ≤ d+1 := by
  have h := (one_wt (tax_nn A) i j).trans p.tax_low
  unfold tax at h
  by_contra! hn
  have he : d+2 ≤ R A i j := by omega
  linarith only [h,mul_nonneg (show 0 ≤ R A i j-d-2 by omega)
      (show 0 ≤ R A i j + d + 1 by have := p.dp; omega),p.dp]

lemma max_degree (i j : X) (h : i ≠ j) : (#(A i ∩ A j):ℤ) ≤ 3*d := by
  have := R_le (G:=A) h; have := p.max_R i j; have := p.dp; omega

lemma max_pos (i : X) : posW q A i ≤ d := by
  apply cs_root (by have := p.dp; omega)
  exact (single_le_sum (f:=fun i => (posW q A i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ _)).trans p.pos_low

lemma increase (hd : d ≤ e) : Tiny q e A :=
  ⟨p.toCandidate,p.dp.trans hd,p.tiny.trans (pow_le_pow_left₀ (by have := p.dp; omega) hd _)⟩

end Tiny

end Full

end
end HMY
