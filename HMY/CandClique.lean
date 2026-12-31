module

public import HMY.CandIndex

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

lemma tile_subcut (D : Wt X) (h : T ⊆ S) (L : Finset X) :
    tile D (S \ T) L + tile D T L = tile D S L := sum_sdiff h

lemma tile_subsplit (hd : Sym D) (h : T ⊆ S) (L : Finset X) :
    tile D L (S \ T) + tile D L T = tile D L S := by
  rw [tile_flip hd L,tile_flip hd L,tile_flip hd L]
  exact tile_subcut D h L

lemma tile_spill (hs : Sym D) (hn : nn D) (h : T ⊆ S) :
    tile D S S ≤ tile D T T + 2*tile D (S \ T) S := by
  linarith only [tile_subcut D h S,tile_subsplit hs h T,tile_flip hs T (S \ T),
    tile_mono hn (Subset.refl (S \ T)) h]

lemma R_area (A : Board X X) (T S : Finset X) :
    tile (R A) T S ≤ (#T:ℤ)*(#S:ℤ) + tile (tax A) T S := by
  have h (i j : X) : R A i j ≤ 1 + tax A i j := by
    unfold tax
    linarith only [sq_nonneg (R A i j - 1)]
  have ht := sum_le_sum (s:=T) fun i _ => sum_le_sum (s:=S) fun j _ => h i j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht

lemma R_cost (A : Board X X) (T S : Finset X) :
    ∑ i ∈ T, ∑ j ∈ S, (R A i j - 1)^2 =
      (#T:ℤ)*(#S:ℤ) + tile (tax A) T S - tile (R A) T S := by
  have h (i j : X) : (R A i j - 1)^2 = 1 + tax A i j - R A i j := by unfold tax; ring
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma z_support : coreSet q A S ⊆ S := filter_subset _ _

lemma core_lb : q^2-10*b₀*q ≤ tile (R A) (coreSet q A S) (coreSet q A S) := by
  linarith only [p.core p.step,p.outside_core,tile_spill (R_sym A) (R_nn A) p.z_support,
    p.refine_q,mul_pos p.ep p.pos]

lemma z_error : (∑ i ∈ S, |idx q A S i - ind (coreSet q A S) i|) +
    (#(coreSet q A S):ℤ) ≤ q+11*b₀ := by
  have he (i : X) (hi : i ∈ S) : q * (|idx q A S i - ind (coreSet q A S) i| +
      ind (coreSet q A S) i) ≤ q * idx q A S i + 2*fluct q A S i := by
    by_cases h : 0 < idx q A S i
    · simp only [ind,coreSet,mem_filter,hi,h,and_self,ite_true,
        abs_of_nonneg (by omega : 0 ≤ idx q A S i - 1),sub_add_cancel]
      have : 0 ≤ fluct q A S i := abs_nonneg _
      omega
    simp only [ind,coreSet,mem_filter,h,and_false,ite_false,sub_zero,add_zero,
      abs_of_nonpos (by omega : idx q A S i ≤ 0),mul_neg,fluct,abs_eq_max_neg]
    have := stripe_nn (R_nn A) S i
    omega
  have ht := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,p.z_total] at ht
  have hc : ∑ i ∈ S, ind (coreSet q A S) i = (#(coreSet q A S):ℤ) := by
    rw [← sum_ind]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [ind,coreSet,hi]
  rw [hc] at ht
  apply (mul_le_mul_iff_right₀ p.pos).mp
  have h₁ := (abs_le.mp p.many_major).2
  linarith only [ht,p.row_z,mul_le_mul_of_nonneg_left h₁ p.pos.le,
    mul_le_mul_of_nonneg_left p.low p.pos.le,p.pos]

lemma bsmall : 10^6*b₀ ≤ q := p.next.late.small
lemma db : 10^6*d*q ≤ b₀*q :=
  p.reduce.trans (mul_le_mul_of_nonneg_right p.next.strict p.pos.le)

lemma many_core : |(#(coreSet q A S):ℤ)-q| ≤ 11*b₀ := by
  have ht := (R_area A (coreSet q A S) (coreSet q A S)).trans
    (add_le_add_right ((tile_le (tax_nn A) _ _).trans p.first_terms.2.2.2) _)
  have he : 0 ≤ ∑ i ∈ S, |idx q A S i - ind (coreSet q A S) i| :=
    sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_le]
  constructor
  · by_contra! hn
    have hu := mul_lt_mul_of_pos_right hn p.pos
    have hq : (#(coreSet q A S):ℤ) ≤ q := by have := p.bp; omega
    linarith only [ht,p.core_lb,hu,p.db,mul_pos p.dp p.pos,
      mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg (#(coreSet q A S)))]
  linarith only [he,p.z_error]

lemma z_tight : (∑ i ∈ S, |idx q A S i - ind (coreSet q A S) i|) ≤ 22*b₀ := by
  linarith only [p.z_error,(abs_le.mp p.many_core).1]

lemma almost_clique :
    ∑ i ∈ coreSet q A S, ∑ j ∈ coreSet q A S, (R A i j - 1)^2 ≤ 40*b₀*q := by
  rw [R_cost]
  have hw : (#(coreSet q A S):ℤ) ≤ q+11*b₀ := by have := (abs_le.mp p.many_core).2; omega
  have ht := (sq_le_sq₀ (Int.natCast_nonneg _) ((Int.natCast_nonneg _).trans hw)).mpr hw
  linarith only [ht,p.core_lb,(tile_le (tax_nn A) (coreSet q A S) (coreSet q A S)).trans
    p.first_terms.2.2.2,p.db,mul_le_mul_of_nonneg_right p.bsmall p.bp.le,
    mul_pos p.dp p.pos,sq_nonneg b₀,mul_pos p.bp p.pos]

end Refined

end Full

end
end HMY
