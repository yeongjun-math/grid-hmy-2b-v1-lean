module

public import HMY.FewEnd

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
variable {e : ℤ}
set_option exponentiation.threshold 10000

namespace Candidate
variable (p : Candidate q A)
include p

lemma up_to_three (hd : 10^200*short A ≤ q^2) : deficit q A ≤ 3 := by
  have h₁ : short A ≤ 5*q := by have := p.short_bound hd; have := p.large; omega
  have h₂ := p.repeat_budget
  have h₃ := total_slots A
  rw [← short,Lift.total_def,p.order] at h₃
  have h₄ : 0 ≤ ∑ i, max (errors A i-2) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have hq := p.large
  by_contra! hn
  have ht := mul_le_mul_of_nonneg_right (show 4 ≤ deficit q A by omega)
    (show 0 ≤ q-1 by omega)
  linarith only [h₁,h₂,h₃,h₄,hq,ht,Int.natCast_nonneg (#(repeated A))]

lemma tolerance_from_short (hd : 10^200*short A ≤ q^2) :
    (#(squares A):ℤ) ≤ 4*q*(q-1) + q / 10^55 := by
  have := p.short_bound hd
  have := p.reserve_gap
  omega

lemma surplus_from_short (hd : 10^200*short A ≤ q^2) :
    ∑ i, max (errors A i-2) 0 ≤ q / 10^55 := by
  have h₁ := p.short_bound hd
  have h₂ := p.tolerance_from_short hd
  have h₃ := total_slots A
  rw [← short,Lift.total_def,p.order] at h₃
  have h₄ := repeats_total p.plain
  have h₅ : 2*(∑ i, max (errors A i-2) 0) ≤ 2*(short A-4*q-2) + q/10^55 := by
    linarith only [h₂,h₃,h₄,Int.natCast_nonneg (#(repeated A))]
  have := p.large
  omega

lemma nonnegative_all (hd : 10^200*short A ≤ q^2) (i : X) : 0 ≤ f q A i := by
  have hq := p.large
  have ht := p.short_bound hd
  have hh : plusMass q A ≤ 10^7 := by
    rw [splitMass]
    apply (mul_le_mul_iff_right₀ p.pos).mp
    linarith only [p.neg_refined,show short A ≤ 5*q by omega,p.pos,mul_le_mul_of_nonneg_left (p.up_to_three hd) p.pos.le]
  have h₁ := (c_upper p.sym q i).trans ((max_clamp q A i).trans hh)
  have h₂ := (single_le_sum (f := fun t => max (errors A t - 2) 0)
    (fun _ _ => le_max_right _ _) (mem_univ i)).trans (p.surplus_from_short hd)
  have h₃ := p.signed i
  by_contra! hn
  have := mul_le_mul_of_nonneg_left (show f q A i ≤ -1 by omega) p.pos.le
  omega

/-- Every candidate satisfies the shortfall bound below.
The usual cycle bound includes the endpoint 2t = q. The application
allowing an extra q−1 cycles uses 2t ≤ q−2. -/
theorem far_two : q^2 < 10^200*short A := by
  by_contra! hd
  have hq := p.large
  let e := q / 10^55
  have h₁ : 1 ≤ e := by unfold e; omega
  have h₂ : 10^54*e ≤ q := by unfold e; omega
  have h₃ : q ≤ e^2 := by
    have hu : 10^56 ≤ e := by unfold e; omega
    have ht : q ≤ 10^56*e := by unfold e; omega
    exact ht.trans (by simpa [sq] using mul_le_mul_of_nonneg_right hu (show 0 ≤ e by omega))
  have hs : short A ≤ 4*q+e := by
    have := p.short_bound hd
    unfold e
    omega
  have h₄ : Few q e A := by
    exact ⟨p,h₁,h₂,h₃,p.nonnegative_all hd,p.up_to_three hd,
      p.surplus_from_short hd,p.tolerance_from_short hd⟩
  exact h₄.impossible hs

end Candidate
end Full

end
end HMY
