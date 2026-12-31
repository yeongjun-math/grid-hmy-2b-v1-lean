module

public import HMY.CandTicket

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


namespace Localized
variable (p : Localized q d A x)
include p

lemma pick_center (he : Jump q r d e) :
    ∃ v ∈ A x, linkDegree A (A x) v ≤ negW q A x + 300000*e ∧
      tile (R A) (remain A (A x) v) (remain A (A x) v) ≤ 300001*e*q := by
  let b := fun v => tile (R A) (remain A (A x) v) (remain A (A x) v)
  have bn : ∀ v, 0 ≤ b v := fun _ => tile_nn (R_nn A) _ _
  have h₀ : 0 < ∑ i ∈ A x, ticket q A (A x) i :=
    by linarith only [p.many_tickets,pow_pos p.pos 2]
  have hb := sum_le_sum (s:=A x) fun i _ =>
    mul_le_mul_of_nonneg_right (ticket_cap p.pos A (A x) i) (bn i)
  rw [← mul_sum] at hb
  have ht : ∑ i ∈ A x, b i ≤ 51000*d*q^2 := p.triple_weight
  have hw : ∑ i ∈ A x, ticket q A (A x) i *
      (e*(linkDegree A (A x) i - negW q A x) + b i) ≤
      300000*d*q*∑ i ∈ A x, ticket q A (A x) i := by
    simp only [mul_add, mul_left_comm (ticket q A (A x) _) e,sum_add_distrib]
    rw [← mul_sum]
    linarith only [hb,mul_le_mul_of_nonneg_left ht p.pos.le,
      mul_le_mul_of_nonneg_left p.summed_ticket he.ep.le,
      mul_le_mul_of_nonneg_right he.late.le (mul_nonneg p.dn.le (sq_nonneg q)),
      mul_le_mul_of_nonneg_left p.many_tickets (mul_nonneg p.dn.le p.pos.le),
      mul_pos p.dn (pow_pos p.pos 3)]
  obtain ⟨v,hv,hw⟩ := weighted_pick (A x) _ _ (ticket_nn q A (A x)) h₀ hw
  refine ⟨v,hv,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ he.ep).mp
    linarith only [bn v,hw,he.reserve]
  · change b v ≤ _
    have hn : 0 ≤ linkDegree A (A x) v := stripe_nn (bit_nn A) _ v
    linarith only [hw,mul_le_mul_of_nonneg_right he.strict p.pos.le,
      mul_le_mul_of_nonneg_left (p.excess_degree x) he.ep.le,
      mul_nonneg he.ep.le hn,mul_pos he.ep p.pos]

lemma keep (he : Jump q r d e) :
    ∃ T ⊆ A x, q+1-300000*e ≤ (#T:ℤ) ∧ (#T:ℤ) ≤ q+1 ∧
      tile (R A) T T ≤ 300001*e*q := by
  obtain ⟨v,_,hv,hh⟩ := p.pick_center he
  have hr := deg_rem A (A x) v
  rw [p.deg_x] at hr
  have := p.pos
  obtain ⟨T,ht,hs⟩ := pick_subset (s:=remain A (A x) v)
    (a:=min (q+1) (#(remain A (A x) v):ℤ)) (by omega) (min_le_right _ _)
  exact ⟨T,ht.trans sdiff_subset,by have := he.ep; omega,by omega,(tile_mono (R_nn A) ht ht).trans hh⟩

end Localized

end Full

end
end HMY
