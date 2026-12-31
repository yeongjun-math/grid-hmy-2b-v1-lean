module

public import HMY.SurplusNorm

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal


/-- All quantities count oriented incidences. The loss allowance includes
the budget needed for pruning. -/
structure Dense (q h : ℤ) (G : Board X X) : Prop extends Plain G where
  hq : 100 ≤ q
  lo : -2 ≤ h
  hi : h ≤ 1
  sz : (Fintype.card X:ℤ) = q^2 + q + 1 + h
  em : target q - 4*q ≤ marks G
  sqs : (#(squares G):ℤ) ≤ q^2

namespace Dense

variable (b : Dense q h G)
include b
lemma qp : 0 < q := by have := b.hq; omega
lemma top : deficit q G ≤ 8*q := by
  have hq := b.hq
  have he := b.em
  unfold target at he
  rw [deficit_eq,b.sz]
  linarith only [he,mul_le_mul_of_nonneg_right b.hi (by omega : 0 ≤ q+1),hq]

lemma normY : ∑ i, ∑ j, (errorGram q G i j)^2 ≤ (6*q)^2 := by
  rw [error_total b.toPlain b.sz]
  have hq := b.hq
  have hs : (Fintype.card X : ℤ) ≤ 2*q^2 := by
    rw [b.sz]; nlinarith only [b.hi,hq]
  have hv := mul_le_mul_of_nonneg_right b.hi (Int.natCast_nonneg (Fintype.card X))
  have ht := mul_le_mul_of_nonneg_left b.top (show 0 ≤ 2*q+1 by omega)
  nlinarith only [hv,hs,ht,b.sqs,hq]

lemma low : -(8*q) ≤ deficit q G := by
  have he : 0 ≤ h*(Fintype.card X:ℤ) + (2*q+1)*deficit q G + #(squares G) := by
    rw [← error_total b.toPlain b.sz]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq := b.hq
  have hv := mul_le_mul_of_nonneg_right b.hi (Int.natCast_nonneg (Fintype.card X))
  apply le_of_mul_le_mul_left _ (show 0 < 2*q+1 by omega)
  nlinarith only [he,hv,b.sz,b.hi,b.sqs,hq]

lemma fsq : ∑ i, (f q G i)^2 ≤ (6*q)^2 := by
  have hy := b.normY
  rw [error_total b.toPlain b.sz,← signed_energy b.toPlain b.sz] at hy
  have hp : 0 ≤ ∑ i, (#(miss G i):ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hr : 0 ≤ ∑ i, ∑ j, (R G i j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  omega

lemma maxdeg (i : X) : (#(G i):ℤ) ≤ 8*q := by
  have he := (single_le_sum (f:=fun x => (f q G x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans b.fsq
  have hf := cs_root (show 0 ≤ 6*q by have := b.hq; omega)
    (show (-f q G i)^2 ≤ (6*q)^2 by rwa [neg_sq])
  rw [deg_f q G i]; have := b.hq; omega

lemma csq : ∑ i, (c q G i)^2 ≤ 320*q^3 := by
  simp_rw [sym_degree b.sym]
  apply (norm_signed b.toPlain q (by have := b.hq; omega : 0 ≤ 6*q) b.normY (f q G)).trans
  have ht := sq_le_sq' b.low b.top
  have hq := b.hq
  rw [← deficit]
  linarith only [ht,mul_le_mul_of_nonneg_left b.fsq (by omega : 0 ≤ q+6*q),
    mul_le_mul_of_nonneg_right hq (sq_nonneg q),sq_nonneg q]

lemma high_cost : (q-1)*negMass q G ≤ (∑ i ∈ high q G, c q G i) + q^2 := by
  have he (i : X) (hi : i ∈ high q G) :
      (q-1)*negW q G i ≤ c q G i + errors G i := by
    have hn := mem_high.mp hi
    rw [negW,max_eq_left (show 0 ≤ -f q G i by omega)]
    linarith only [b.hi,hn,signed_degree b.toPlain b.sz i,Int.natCast_nonneg #(miss G i)]
  have ht : ∑ i ∈ high q G, negW q G i = negMass q G := by
    apply sum_subset (subset_univ _)
    intro i _ hn
    rw [negW,max_eq_right (show -f q G i ≤ 0 by simp only [mem_high] at hn; omega)]
  have hs := sum_le_sum he
  rw [← mul_sum,ht,sum_add_distrib] at hs
  exact hs.trans (add_le_add le_rfl
    ((weight_total (er_nn G) _).trans ((er_sum b.toPlain).trans b.sqs)))

lemma neg_bound : negMass q G ≤ 2000*q := by
  have hq := b.hq
  have hx : 0 ≤ negMass q G := negMass_nn _ _
  have he (i : X) (_ : i ∈ high q G) :
      2*q*c q G i ≤ q^2*negW q G i + (c q G i)^2 := by
    have hn : 1 ≤ negW q G i := by
      unfold negW
      have hh := mem_high.mp (show i ∈ high q G by assumption)
      omega
    linarith only [sq_nonneg (q-c q G i),mul_le_mul_of_nonneg_left hn (sq_nonneg q)]
  have hs := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hs
  have hm : ∑ i ∈ high q G, negW q G i ≤ negMass q G := weight_total (neg_nn _ _) _
  have hc := (weight_total (fun i => sq_nonneg (c q G i)) (high q G)).trans b.csq
  have hl := mul_le_mul_of_nonneg_left b.high_cost (show 0 ≤ 2*q by omega)
  apply le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg q),hs,hc,hl,
    mul_le_mul_of_nonneg_right hq (show 0 ≤ q * negMass q G by positivity),
    show 0 ≤ q^3 by positivity]

lemma mass : ∑ i, |f q G i| ≤ 10000*q := by
  have he (i : X) : |f q G i| = posW q G i + negW q G i := by
    rw [abs_eq_max_neg]; unfold posW negW; omega
  simp_rw [he,sum_add_distrib]
  rw [← plusMass,← negMass,splitMass]
  have := b.neg_bound
  have := b.top
  have := b.hq
  omega

lemma positive : ∑ i, posW q G i ≤ 10000*q := by
  rw [← plusMass,splitMass]
  linarith only [b.top,b.hq,b.neg_bound]
end Dense


end Removal

end
end HMY
