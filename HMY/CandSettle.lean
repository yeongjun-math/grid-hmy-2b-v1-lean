module

public import HMY.CandNormalCut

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


structure Settled (q r d : ℤ) (A : Board X X) (S : Finset X) : Prop extends Reduced q d A S where
  scale : Window q r d
  width : (#S:ℤ) ≤ r*q
  inside : tile (turns A univ) S S ≤ d*q
  shock : blast A S ≤ d*q

namespace Reduced
variable (p : Reduced q d A S)
include p

lemma norm_small {T : Finset X} (hr : Window q r d) (ht : (#T:ℤ) ≤ r*q) :
    ∑ i, (touch A T i)^2 ≤ 2*r^2*q^2 := by
  linarith only [p.touch_norm T,pow_le_pow_left₀ (Int.natCast_nonneg _) ht 2,
    mul_le_mul_of_nonneg_left ht p.pos.le,
    mul_le_mul_of_nonneg_right (show 4*r ≤ r^2 by nlinarith [hr.large]) (sq_nonneg q)]

lemma reserve_sq (hr : Window q r d) (hs : (#S:ℤ) ≤ r*q) :
    ∑ i, (reserve q A S i)^2 ≤ 10*r^2*q^2 := by
  have he (i : X) : (reserve q A S i)^2 ≤ 2*(f q A i)^2 + 2*(touch A S i)^2 := by
    rw [reserve_eq]
    linarith only [sq_nonneg (f q A i - touch A S i)]
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  linarith only [hh,p.energy,p.norm_small hr hs,mul_le_mul_of_nonneg_right hr.small p.pos.le,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hr.r1 (n:=2)) (sq_nonneg q),sq_nonneg q]

lemma surplus_limit (h : Jump q r d e) (hs : (#S:ℤ) ≤ r*q) :
    100*(-surplus q A S) ≤ e*q := by
  have hx := (weight_total (fun i => sq_nonneg (f q A i)) S).trans p.energy
  have hy := (weight_total (fun i => sq_nonneg (reserve q A S i)) S).trans
    (p.reserve_sq h.early hs)
  have hz := (sum_mul_sq_le_sq_mul_sq S (f q A) (reserve q A S)).trans
    (mul_le_mul hx hy (sum_nonneg (fun _ _ => sq_nonneg _))
      (by have := h.dp; have := p.pos; positivity))
  apply h.scaled (i:=3) (by decide)
  unfold surplus term
  linarith only [hz,mul_le_mul_of_nonneg_right h.big
    (show 0 ≤ r^2*d*q^3 by have := h.dp; have := p.pos; positivity),
    sq_nonneg (∑ i ∈ S, f q A i * reserve q A S i)]

lemma settle (h : Jump q r d e) (hs : (#S:ℤ) ≤ r*q) :
    Settled q r e A S := by
  have he := (outside_blast p.plain p.even p.reg p.clean).1
  have hc : tile (turns A univ) S S + 4*blast A S ≤ e*q := by
    linarith only [he,p.aggregate,cover_tax p.plain p.clean,p.cycles,p.order,size_cut S,
      p.surplus_limit h hs,tile_nn (tax_nn A) S (univ \ S),p.internal h.early hs,hs,
      h.more (i:=0) (by decide),mul_le_mul_of_nonneg_right h.late.room₁ p.pos.le,p.highF,p.pos,
      mul_le_mul_of_nonneg_right h.big p.pos.le]
  have hb : Reduced q e A S := { p with
    cycles := by linarith only [p.cycles,mul_le_mul_of_nonneg_right h.strict p.pos.le]
    cap := fun i => (p.cap i).trans h.strict
    tax_low := p.tax_low.trans (pow_le_pow_left₀ h.dp.le h.strict 2) }
  exact ⟨hb,h.late,hs,by linarith only [hc,blast_nn A S],by
    linarith only [hc,tile_nn (turns_nn A univ) S S,blast_nn A S]⟩

end Reduced

end Full

end
end HMY
