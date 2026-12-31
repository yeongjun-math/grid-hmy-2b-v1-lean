module

public import HMY.CandHoles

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

namespace SparseHoles
variable (p : SparseHoles q r d A S)
include p

lemma largeR : 10^6 ≤ r := p.scale.large
lemma rp : 0 < r := p.scale.rp
lemma dp : 0 < d := p.scale.dp
lemma dq : 10^6*q ≤ d*q := by
  have := p.scale.room₁
  have := p.largeR
  exact mul_le_mul_of_nonneg_right (by omega) p.pos.le
lemma smallS : 10^6*(#S:ℤ) ≤ d*q := by
  linarith only [p.width,mul_le_mul_of_nonneg_right p.scale.room₁ p.pos.le]

lemma busy :
    q^2-2*d*q ≤ (#(far A (R A) (univ \ S)):ℤ) := by
  linarith only [cut_bound (univ \ S) (far A (R A) (univ \ S)),size_cut S,p.full,
    p.smallS,p.order,p.pos,Int.natCast_nonneg (#S),mul_pos p.dp p.pos]

lemma link_lb :
    q^2-2*d*q ≤ tile (R A) (univ \ S) (univ \ S) :=
  p.busy.trans (far_tile (Or.inl rfl) (Subset.refl _))

lemma missing_upper : tile (U A) (univ \ S) S ≤ q^2+4*q := by
  have h := p.simple_budget
  have ht : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hh : wt (U A) = ∑ i, (#(miss A i):ℤ) := by simp_rw [wt,hole_row]
  linarith only [h,ht,hh,p.holes_part,tile_nn (U_nn A) S S]

lemma span : r * (∑ i ∈ S, reserve q A S i) ≤ d*q := by
  have ht := (cs_on S (reserve q A S)).trans (mul_le_mul p.width
    (p.reserve_norm S p.largeR p.width) (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg p.rp.le p.pos.le))
  have he := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
  apply cs_root (mul_nonneg p.dp.le p.pos.le)
  linarith only [he,mul_le_mul_of_nonneg_right (p.scale.deep (i:=5) (by decide)) (sq_nonneg q),
    show 0 ≤ r^5*q^3 by have := p.rp; have := p.pos; positivity]

lemma charge_pos (i : X) : (q+1)*f q A i ≤ stripe (back A (U A)) (univ \ S) i +
    2*r*(q+1) := by
  have hh := p.signed i
  have ht := stripe_cut (U A) S i
  rw [hole_row] at ht
  have hx : stripe (U A) S i ≤ (#S:ℤ) := by
    simpa [stripe] using isum_hi (s:=S)
      (w:=U A i) (a:=1) (fun j _ => by unfold U; split <;> norm_num)
  have hy : stripe (front A (U A)) (univ \ S) i ≤ 102*q := by
    rw [stripe_front]
    refine (stripe_mono (U_nn A) inter_subset_left i).trans ?_
    have hu := isum_hi (s:=A i) (w:=U A i) (a:=1)
      (fun j _ => by unfold U; split <;> norm_num)
    rw [mul_one] at hu
    exact hu.trans (p.deg_bound i)
  have hf : f q A i ≤ q+1 := by unfold f; omega
  rw [back,stripe_sub]
  linarith only [hh,ht,hx,hy,hf,p.width,neg_le_abs (c q A i),p.c_bound i,
    er_nn A i,mul_le_mul_of_nonneg_right p.largeR p.pos.le,p.pos,p.largeR]

lemma term_pos (i : X) : term q A S i ≤ stripe (back A (U A)) (univ \ S) i +
    2*r*reserve q A S i := by
  apply (mul_le_mul_iff_right₀ (show 0 < q+1 by have := p.pos; omega)).mp
  have h := mul_le_mul_of_nonneg_right (p.charge_pos i) (p.roomy i)
  have hh := mul_le_mul_of_nonneg_left (reserve_le q A S i)
    (stripe_nn (back_nn A (U_nn A)) (univ \ S) i)
  unfold term
  linarith only [h,hh]

lemma against : surplus q A S ≤ tile (back A (U A)) (univ \ S) S + 2*d*q := by
  have h := sum_le_sum (s:=S) fun i _ => p.term_pos i
  rw [sum_add_distrib,← mul_sum,← tile,← surplus] at h
  rw [back_sub,tile_flip (U_sym A),tile_flip (front_sym p.plain (U_sym A))] at h
  rw [back_sub]
  linarith only [h,p.span]

end SparseHoles

end Full

end
end HMY
