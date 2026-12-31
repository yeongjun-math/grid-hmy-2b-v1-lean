module

public import HMY.CandNormal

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


namespace Reduced
variable (p : Reduced q d A S)
include p

lemma complete (hi : i ∈ univ \ S) : f q A i = 0 := gap_on p.reg hi

lemma full_deg (hi : i ∈ univ \ S) : (#(A i):ℤ) = q+1 := by rw [deg_f q A i,p.complete hi,sub_zero]

lemma support_f : ∑ i ∈ S, f q A i = deficit q A := by
  apply tile_ss
  intro i hi; exact p.complete (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

lemma weigh : ∑ i ∈ univ \ S, c q A i = (q+1)*deficit q A - surplus q A S := by
  simp_rw [sym_degree p.sym]
  rw [load_sum,p.sym,← p.support_f,mul_sum,surplus,← sum_sub_distrib]
  have hh (i : X) (hi : i ∉ S) : f q A i * (#(A i ∩ (univ \ S)):ℤ) = 0 := by
    rw [p.complete (mem_sdiff.mpr ⟨mem_univ _,hi⟩),zero_mul]
  rw [← tile_ss S hh]
  apply sum_congr rfl
  intro i _
  unfold term reserve touch; ring

lemma aggregate :
    tile (U A) (univ \ S) univ = tile (R A) (univ \ S) univ +
      (q+1)*deficit q A - surplus q A S := by
  have hh (i : X) (hi : i ∈ univ \ S) :
      stripe (U A) univ i = stripe (R A) univ i + c q A i := by
    change row (U A) i = errors A i + _
    rw [hole_row,p.signed,p.complete hi,mul_zero,zero_add,add_comm]
  rw [tile,sum_congr rfl hh,sum_add_distrib,p.weigh,← tile]
  ring

lemma outer (i : X) : touch A (univ \ S) i ≤ q+1 := by
  let L := univ \ S
  have hh (j : X) (_ : j ∈ univ) :
      meetOn A L i j ≤ 1 + (if i=j then touch A L i - 1 else 0) := by
    by_cases h : i=j
    · subst j; simp [meetOn,touch]
    have he := p.clean.meet p.plain i j
    simpa [meetOff,h,L] using he
  have hv := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,p.order,sum_ite_eq,
    ite_eq_left (mem_univ i)] at hv
  have ht := meetOn_identity p.plain L {i} univ
  have he (j : X) (hj : j ∈ L) : touch A univ j = q+1 := by
    rw [touch,inter_univ,p.full_deg hj]
  have hn (j : X) : touch A {i} j = ind (A i) j := by
    rw [← stripe_line,stripe,sum_singleton,line_sym p.plain]; rfl
  rw [tile,sum_singleton,sum_congr rfl (fun j hj =>
    congrArg₂ (· * ·) (hn j) (he j hj)),← sum_mul] at ht
  have hm : (∑ j ∈ L, ind (A i) j) = stripe (line A) L i := rfl
  rw [hm,stripe_line,stripe] at ht
  apply (mul_le_mul_iff_right₀ p.pos).mp
  unfold L at ht hv
  linarith only [hv,ht]

lemma roomy (i : X) : 0 ≤ reserve q A S i := sub_nonneg.mpr (p.outer i)

lemma internal (hr : Window q r d) (hs : (#S:ℤ) ≤ r*q) :
    100*tile (line A) S S ≤ d*q := by
  apply hr.cost_le (i:=4) (by decide)
  have hh := p.between S S
  simp_rw [tile,stripe_line,touch]
  have hk : (#S:ℤ)^2 + 4*q*(#S:ℤ) ≤ 2*r^2*q^2 := by
    linarith only [pow_le_pow_left₀ (Int.natCast_nonneg _) hs 2,
      mul_le_mul_of_nonneg_left hs p.pos.le,
      mul_le_mul_of_nonneg_right (show 4*r ≤ r^2 by nlinarith [hr.large]) (sq_nonneg q)]
  have hu := mul_le_mul hs hk (show 0 ≤ (#S:ℤ)^2+4*q*(#S:ℤ) by have := p.pos; positivity)
    (mul_nonneg hr.rp.le p.pos.le)
  linarith only [hh,hu,sq_nonneg (∑ i ∈ S, (#(A i ∩ S):ℤ)),mul_le_mul_of_nonneg_right hr.large (show 0 ≤ r^3*q^3 by have := hr.rp; have := p.pos; positivity)]

end Reduced

end Full

end
end HMY
