module

public import HMY.CandThird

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


def ticket (q : ℤ) (A : Board X X) (T : Finset X) (i : X) :=
  max (q - linkDegree A T i) 0

lemma ticket_nn (q : ℤ) (A : Board X X) (T : Finset X) (i : X) :
    0 ≤ ticket q A T i := le_max_right _ _
lemma ticket_cap (hq : 0 < q) (A : Board X X) (T : Finset X) (i : X) :
    ticket q A T i ≤ q := by
  have h : 0 ≤ linkDegree A T i := stripe_nn (bit_nn A) T i
  unfold ticket; omega

lemma weighted_pick (T : Finset X) (w f : X → ℤ) (hn : ∀ i, 0 ≤ w i)
    (hp : 0 < ∑ i ∈ T, w i)
    (hh : ∑ i ∈ T, w i*f i ≤ h*∑ i ∈ T, w i) : ∃ i ∈ T, f i ≤ h := by
  by_contra! he
  have h := sum_le_sum (s:=T) fun i hi => mul_le_mul_of_nonneg_left
    (show h+1 ≤ f i from he i hi) (hn i)
  rw [← sum_mul] at h
  linarith only [h,hp,hh]

namespace Localized
variable (p : Localized q d A x)
include p

lemma many_tickets : q^2 ≤ 3*∑ i ∈ A x, ticket q A (A x) i := by
  have he := sum_le_sum (s:=A x) fun i _ => le_max_left (q - linkDegree A (A x) i) 0
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,p.deg_x] at he
  change _ - tile (bit A) (A x) (A x) ≤ ∑ i ∈ A x, ticket q A (A x) i at he
  linarith only [he,p.links_upper,p.pos,
    mul_le_mul_of_nonneg_right (p.excess_degree x) p.pos.le,
    mul_le_mul_of_nonneg_right p.bulk p.pos.le,sq_nonneg q]

lemma one_ticket (i : X) :
    ticket q A (A x) i * (linkDegree A (A x) i - negW q A x) ≤
      (q+negW q A x)*linkDegree A (A x) i - (linkDegree A (A x) i)^2 -
        q*negW q A x + 2*q*max (linkDegree A (A x) i-q) 0 := by
  have hu := (deg_cap A (A x) i).trans p.deg_short
  have hv := neg_nn q A x
  unfold ticket
  by_cases h : linkDegree A (A x) i ≤ q
  · rw [max_eq_left (by omega : 0 ≤ q - linkDegree A (A x) i),
      max_eq_right (by omega : linkDegree A (A x) i-q ≤ 0)]
    exact le_of_eq (by ring)
  rw [max_eq_right (by omega : q - linkDegree A (A x) i ≤ 0),
    max_eq_left (by omega : 0 ≤ linkDegree A (A x) i-q)]
  linarith only [mul_nonneg (show 0 ≤ linkDegree A (A x) i-q by omega)
    (show 0 ≤ 2*q-linkDegree A (A x) i + negW q A x by omega)]

lemma summed_ticket :
    ∑ i ∈ A x, ticket q A (A x) i * (linkDegree A (A x) i - negW q A x) ≤ 30000*d*q^2 := by
  have hh := sum_le_sum (s:=A x) fun i _ => p.one_ticket i
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_const,nsmul_eq_mul,p.deg_x] at hh
  rw [← mul_sum] at hh
  have he : (∑ i ∈ A x, linkDegree A (A x) i) ≤ 2*q*negW q A x + 410*d*q := p.links_upper
  have h₁ := mul_le_mul_of_nonneg_left he (add_nonneg p.pos.le (neg_nn q A x))
  linarith only [hh,h₁,p.second_lb,mul_le_mul_of_nonneg_left p.few_excess p.pos.le,
    mul_le_mul_of_nonneg_right (p.excess_degree x) (mul_nonneg p.dn.le p.pos.le),
    mul_nonneg p.pos.le (neg_nn q A x),mul_nonneg p.dn.le (sq_nonneg q)]

end Localized

end Full

end
end HMY
