module

public import HMY.CandMeet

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

def tag (A : Board X X) (z : X × X) := R A z.1 z.2 + U A z.1 z.2
def shadow (A : Board X X) (S : Finset X) (i j : X) :=
  ∑ x ∈ A i, ∑ y ∈ A j ∩ S, tag A (x,y)

lemma tag_nn (A : Board X X) (z : X × X) : 0 ≤ tag A z :=
  add_nonneg (R_nn _ _ _) (U_nn _ _ _)

lemma shadow_num {a b m w q : ℤ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hq : 0 ≤ q) :
    100*m*w*q*(a*b) ≤ (m^2+100*m*w*q)*a^2 + 2500*w^2*q^2*pairs b := by
  by_cases h : b = 0
  · rw [h]; simp only [mul_zero,pairs,zero_mul]; positivity
  have h₀ : a ≤ a^2 := by have hh := pairs_nn a; unfold pairs at hh; nlinarith only [hh]
  have h₁ : (b-1)^2 ≤ pairs b := by unfold pairs; nlinarith [show 1 ≤ b by omega]
  linarith only [sq_nonneg (m*a - 50*w*q*(b-1)),
    mul_le_mul_of_nonneg_left h₀ (show 0 ≤ m*w*q by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ w^2*q^2 by positivity)]

namespace Candidate
variable (p : Candidate q A)
include p

lemma tag_bound : ∑ z, tag A z ^ 2 ≤ 10*q^2 := by
  rw [Fintype.sum_prod_type]
  have hs (a b : X) : tag A (a,b)^2 = R A a b ^ 2 + U A a b := by
    unfold tag
    simp only [add_sq, U_sq,mul_assoc, R_U,mul_zero,add_zero]
  simp_rw [hs,sum_add_distrib]
  change (∑ a, ∑ b, R A a b ^ 2) + ∑ a, row (U A) a ≤ _
  simp_rw [hole_row]
  have ht : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ht,p.simple_budget,R_sq p.plain,p.cycles_max,sq_nonneg q,mul_le_mul_of_nonneg_right p.large p.pos.le]

lemma tail_count (M : Finset (X × X)) (hm : Independent M) (S : Finset X) :
    q^2 * (∑ z ∈ univ ×ˢ S, pairs (visitors A M z)) ≤
      820*q^3*(#M:ℤ) + 2*(#S:ℤ)*(#M:ℤ)^2 + 16*q^4 := by
  have hh := p.restricted (M.image Prod.snd) S
  rw [card_image_of_injOn hm.2] at hh
  have hc : 3*(#(squares A):ℤ) ≤ 16*q^2 := by
    linarith only [p.cycles_max,mul_le_mul_of_nonneg_right p.large p.pos.le,p.pos]
  linarith only [hh,mul_le_mul_of_nonneg_left (match_restrict p.plain hm S) (sq_nonneg q),
    mul_le_mul_of_nonneg_left hc (sq_nonneg q)]

lemma shadow_sum (M : Finset (X × X)) (S : Finset X) :
    ∑ z ∈ M, shadow A S z.1 z.2 =
      ∑ u ∈ univ ×ˢ S, tag A u * visitors A M u := by
  have hh (z : X × X) : shadow A S z.1 z.2 =
      load (rectangle A) (fun u => ind (univ ×ˢ S) u * tag A u) z := by
    rw [load, inc_sum]
    have hs : rectangle A z ∩ (univ ×ˢ S) = A z.1 ×ˢ (A z.2 ∩ S) := by
      ext; simp [rectangle, and_assoc]
    rw [hs,sum_product]
    rfl
  simp_rw [hh]
  rw [load_sum,(rect_plain p.plain).sym]
  simp_rw [mul_assoc]
  rw [inc_sum,univ_inter]
  rfl

lemma shadow_cost {M : Finset (X × X)} (hm : Independent M) (S : Finset X)
    {w : ℤ} (hw : 1 ≤ w) :
    100*(#M:ℤ)*w*q*(∑ z ∈ M, shadow A S z.1 z.2) ≤
      10*((#M:ℤ)^2+100*(#M:ℤ)*w*q)*q^2 +
        2500*w^2*(820*q^3*(#M:ℤ) + 2*(#S:ℤ)*(#M:ℤ)^2 + 16*q^4) := by
  have hq := p.pos
  have hh := sum_le_sum (s:=univ ×ˢ S) fun z _ =>
    shadow_num (tag_nn A z) (touch_nn (rectangle A) M z)
      (Int.natCast_nonneg (#M)) (show 0 ≤ w by omega) hq.le
  change (∑ z ∈ univ ×ˢ S, 100*(#M:ℤ)*w*q*(tag A z * visitors A M z)) ≤
    ∑ z ∈ univ ×ˢ S, (((#M:ℤ)^2+100*(#M:ℤ)*w*q)*tag A z^2 +
        2500*w^2*q^2*pairs (visitors A M z)) at hh
  rw [p.shadow_sum]
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have ht := (weight_total (fun z => sq_nonneg (tag A z)) (univ ×ˢ S)).trans p.tag_bound
  linarith only [hh,mul_le_mul_of_nonneg_left ht
      (show 0 ≤ (#M:ℤ)^2+100*(#M:ℤ)*w*q by positivity),
    mul_le_mul_of_nonneg_left (p.tail_count M hm S) (sq_nonneg w)]

end Candidate

end Full

end
end HMY
