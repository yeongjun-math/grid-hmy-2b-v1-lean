module

public import HMY.CandBurnBalance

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

lemma burn_mark (h : Jump q r d e) (h' : Jump q r e a₀) :
    target q - marks (extinguish q A S) ≤ 4000*r*a₀ := by
  have ht : marks A = target q + (q+1-deficit q A) := by
    rw [deficit_eq,p.order,target]; ring
  have he : marks A - marks (extinguish q A S) = loss A (extinguish q A S) :=
    loss_marks (cull_sub _ _)
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [(p.burn_bounds h h').1,(bridge_bounds p.plain p.clean).1,
    p.cycles,congrArg (q * ·) he,congrArg (q * ·) ht,
    mul_le_mul_of_nonneg_right (h.after h').strict p.pos.le,
    mul_le_mul_of_nonneg_right p.scale.r1 (mul_pos h'.ep p.pos).le,mul_pos h'.ep p.pos]

lemma burn_cycles (h : Jump q r d e) (h' : Jump q r e a₀) :
    (#(squares (extinguish q A S)):ℤ) ≤ 14000*r*a₀*q := by
  have en : Enlarge (extinguish q A S) A := cull_sub _ _
  have b : Plain (extinguish q A S) := cull_plain p.plain _
  linarith only [(bridge_bounds b (sub_unique en p.clean)).2,
    (sub_tile (sub_turns en univ) S S).trans p.inside,(p.burn_bounds h h').2,
    mul_le_mul_of_nonneg_right (h.after h').strict p.pos.le,
    mul_le_mul_of_nonneg_right p.scale.r1 (mul_pos h'.ep p.pos).le,mul_pos h'.ep p.pos]

lemma free_subgraph (h : Jump q r d e) (h' : Jump q r e a₀)
    (hr : 10^1300 ≤ r) (hq : 10^1850 ≤ q) :
    ∃ G, Simple G ∧ Enlarge G A ∧ 100*(target q - marks G) ≤ q := by
  let B := extinguish q A S
  have en : Enlarge B A := cull_sub _ _
  have b : Plain B := cull_plain p.plain _
  have hh : 14000*10^1200*r*a₀ ≤ q := by
    linarith only [h'.late.tiny (i:=2) (by decide),
      mul_le_mul_of_nonneg_right hr (mul_pos p.rp h'.ep).le,mul_pos p.rp h'.ep]
  have hc : 10^1200 * (#(squares B):ℤ) ≤ q^2 := by
    unfold B
    linarith only [p.burn_cycles h h',mul_le_mul_of_nonneg_right hh p.pos.le]
  have ht : 1000*(target q - marks B) ≤ q := by
    unfold B
    linarith only [p.burn_mark h h',hh,mul_pos p.rp h'.ep]
  obtain ⟨G,g,hg,hl⟩ := delete_few (w:=10^150) (q:=q) (h:=0) le_rfl
    (by norm_num; omega) b (by norm_num) (by norm_num) p.sz
    (by linarith only [ht,p.pos]) (by norm_num; exact hc)
  exact ⟨G,g,hg.trans en,by linarith only [loss_marks hg,ht,hl,p.pos]⟩

end Settled

end Full

end
end HMY
