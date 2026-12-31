module

public import HMY.CandGroupWeights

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

structure Refined (q r d e b₀ : ℤ) (A : Board X X) (S : Finset X) : Prop extends
    SparseHoles q r d A S where
  step : Jump q r d e
  next : Jump q r e b₀

def idx (q : ℤ) (A : Board X X) (S : Finset X) (i : X) := ind (major A S) i - f q A i
def coreSet (q : ℤ) (A : Board X X) (S : Finset X) := S.filter fun i => 0 < idx q A S i
def fluct (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :=
  |stripe (R A) S i - q*idx q A S i|

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma bp : 0 < b₀ := p.next.ep
lemma ep : 0 < e := p.step.ep
lemma reduce : 10^6*d*q ≤ e*q := mul_le_mul_of_nonneg_right p.step.small p.pos.le
lemma refine_q : 10^6*e*q ≤ b₀*q := mul_le_mul_of_nonneg_right p.next.small p.pos.le
lemma small_e : 10^6*q ≤ e*q := p.dq.trans
  (mul_le_mul_of_nonneg_right p.step.strict p.pos.le)
lemma small_b : 10^6*q ≤ b₀*q := p.small_e.trans
  (mul_le_mul_of_nonneg_right p.next.strict p.pos.le)

lemma clean_size : |(#(clean A S):ℤ) - q^2| ≤ 21*e*q := by
  rw [abs_le]
  have hh := p.clean_count p.step
  have ht : (#(clean A S):ℤ) ≤ Fintype.card X := Int.ofNat_le.mpr (card_le_univ _)
  constructor <;> linarith only [hh,ht,p.order,size_cut (clean A S),p.small_e,p.pos]

lemma group_approx :
    ∑ i ∈ S, |groups A S i - q * ind (major A S) i| ≤ 2*b₀*q := by
  linarith only [p.major_error,p.unclean_inc p.step p.next,p.smallS,p.dq,p.reduce,p.refine_q,p.pos]

lemma many_major : |(#(major A S):ℤ)-q| ≤ 3*b₀ := by
  apply (mul_le_mul_iff_right₀ p.pos).mp
  rw [← show |q*((#(major A S):ℤ)-q)| = q*|(#(major A S):ℤ)-q| by rw [abs_mul,abs_of_pos p.pos]]
  have h₁ := abs_le.mp (p.major_size.trans p.group_approx)
  have h₂ := abs_le.mp p.clean_size
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,p.refine_q,mul_pos p.ep p.pos]

lemma row_U :
    ∑ i ∈ S, |row (U A) i - q*ind (major A S) i| ≤ 3*b₀*q := by
  have h (i : X) (_ : i ∈ S) : |row (U A) i - q*ind (major A S) i| ≤
      |row (U A) i - groups A S i| + |groups A S i - q*ind (major A S) i| :=
    abs_sub_le _ _ _
  have he := sum_le_sum h
  rw [sum_add_distrib,p.hub_weight] at he
  linarith only [he,p.missing_upper,p.first_terms.1,(abs_le.mp p.clean_size).1,
    p.group_approx,p.dq,p.reduce,p.refine_q,p.pos]

lemma row_z : ∑ i ∈ S, fluct q A S i ≤ 4*b₀*q := by
  have h (i : X) (_ : i ∈ S) : fluct q A S i ≤
      |row (U A) i - q*ind (major A S) i| + |c q A i| + stripe (R A) (univ \ S) i := by
    have ht := stripe_cut (R A) S i
    change _ = errors A i at ht
    rw [fluct,idx,hole_row,p.signed,mul_sub]
    have := stripe_nn (R_nn A) (univ \ S) i
    simp only [abs_eq_max_neg]
    omega
  have he := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← tile,tile_flip (R_sym A)] at he
  linarith only [he,p.row_U,p.c_on p.step,p.crossing p.step,p.refine_q,
    mul_pos p.ep p.pos]

lemma z_total : ∑ i ∈ S, idx q A S i = (#(major A S):ℤ) - deficit q A := by
  rw [← p.support_f]
  unfold idx
  rw [sum_sub_distrib,← sum_ind]
  congr 1
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp [ind,major,hi]

lemma outside_core : tile (R A) (S \ coreSet q A S) S ≤ 4*b₀*q := by
  have hh (i : X) (hi : i ∈ S \ coreSet q A S) : stripe (R A) S i ≤ fluct q A S i := by
    have hz : idx q A S i ≤ 0 := le_of_not_gt fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    have hn := mul_nonpos_of_nonneg_of_nonpos p.pos.le hz
    exact (show stripe (R A) S i ≤ stripe (R A) S i - q*idx q A S i by omega).trans (le_abs_self _)
  exact (sum_le_sum hh).trans ((weight_mono (fun i => abs_nonneg _) sdiff_subset).trans p.row_z)

end Refined

end Full

end
end HMY
