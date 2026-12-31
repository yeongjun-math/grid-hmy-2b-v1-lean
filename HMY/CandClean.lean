module

public import HMY.CandPartner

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

lemma tidy_cost (hi : i ∈ far A (R A) (univ \ S)) :
    ind (far A (R A) (univ \ S) \ tidy A S) i + 1 ≤
      stripe (U A) S i + 2*stripe (R A) S i := by
  have hh := (p.forced hi).trans (stripe_front_le (both_nn A) _ _ _)
  rw [both,stripe_add] at hh
  have h₀ := stripe_nn (U_nn A) S i
  have h₁ := stripe_nn (R_nn A) S i
  have h₂ := stripe_cut (R A) S i
  have h₃ := stripe_cut (U A) S i
  rw [(p.thin.far_val (Or.inl rfl) hi).1] at h₂
  rw [p.hollow (far_mem hi)] at h₃
  rw [ind]
  split
  next h =>
    have hn := (mem_sdiff.mp h).2
    simp only [tidy,mem_filter,hi,true_and] at hn
    omega
  omega

lemma bad_far (j : Jump q r d e) :
    (#(far A (R A) (univ \ S) \ tidy A S):ℤ) ≤ 5*e*q := by
  let L := univ \ S
  let T := far A (R A) L
  have ht : T ⊆ L := filter_subset _ _
  have he := sum_le_sum (s:=T) fun i hi => p.tidy_cost hi
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,← tile,← tile] at he
  have hh : ∑ i ∈ T, ind (T \ tidy A S) i = (#(T \ tidy A S):ℤ) := by
    rw [← sum_ind]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [ind,hi]
  change (∑ i ∈ T, ind (T \ tidy A S) i) + _ ≤ _ at he
  rw [hh] at he
  have hu := (tile_mono (U_nn A) ht (Subset.refl S)).trans p.missing_upper
  have hr := (tile_mono (R_nn A) ht (Subset.refl S)).trans (p.crossing j)
  unfold T L at he hu hr
  linarith only [he,hu,hr,p.busy,p.dq,p.pos,mul_le_mul_of_nonneg_right j.small p.pos.le]

lemma clean_count (j : Jump q r d e) :
    (#(univ \ clean A S):ℤ) ≤ 20*e*q := by
  have ht := cut_bound (far A (R A) (univ \ S)) (tidy A S)
  linarith only [ht,size_cut (tidy A S),p.bad_far j,p.busy,p.clean_loss,p.dq,p.order,p.pos,
    mul_le_mul_of_nonneg_right j.small p.pos.le]

lemma unclean_inc (j : Jump q r d e) (k : Jump q r e b₀) :
    ∑ i ∈ S, touch A (univ \ clean A S) i ≤ b₀*q := by
  unfold touch
  rw [inter_swap A p.sym]
  apply cs_root (mul_nonneg k.ep.le p.pos.le)
  have hh := p.between (univ \ clean A S) S
  have hq := p.pos
  have hr := p.rp
  have he := j.ep
  have hw := (sq_le_sq₀ (Int.natCast_nonneg _) ((Int.natCast_nonneg _).trans p.width)).mpr p.width
  have hu : (#S:ℤ)^2 + 4*q*(#S:ℤ) ≤ 2*r^2*q^2 := by
    linarith only [hw,mul_le_mul_of_nonneg_left p.width hq.le,
      mul_le_mul_of_nonneg_right p.largeR (show 0 ≤ r*q^2 by positivity),
      show 0 ≤ r*q^2 by positivity]
  have ht := hh.trans (mul_le_mul (p.clean_count j) hu (by positivity) (by positivity))
  linarith only [ht,mul_le_mul_of_nonneg_right (k.space (i:=2) (by decide)) (sq_nonneg q),
    show 0 ≤ r^2*e*q^3 by positivity]

lemma tag_out (j : Jump q r d e) :
    tile (tax A) S univ + tile (R A) S (univ \ S) + tile (U A) S S ≤ 3*e*q := by
  rw [tile_flip (R_sym A) S]
  linarith only [p.crossing j,p.first_terms.1,p.first_terms.2.2.2,tile_le (tax_nn A) S univ,
    mul_le_mul_of_nonneg_right j.small p.pos.le,mul_pos p.dp p.pos]

end SparseHoles

end Full

end
end HMY
