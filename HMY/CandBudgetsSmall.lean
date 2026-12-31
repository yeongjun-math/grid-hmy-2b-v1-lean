module

public import HMY.CandBlockBound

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


namespace Settled
variable (p : Settled q r d A S)
include p

lemma dp : 0 < d := p.scale.dp
lemma rp : 0 < r := p.scale.rp
lemma big : 10^6 ≤ r := p.scale.large
lemma dq : q ≤ d*q := le_mul_of_one_le_left p.pos.le p.dp
lemma s_card : 10^6*(#S:ℤ) ≤ d*q := by
  linarith only [p.width,mul_le_mul_of_nonneg_right p.scale.room₁ p.pos.le]
lemma dense : (#S:ℤ) ≤ r*q := p.width

lemma degrees (i : X) : (#(A i):ℤ) ≤ 2*q := by
  have := p.deg_bound i
  have := p.scale.small
  have := p.dp
  omega

lemma touch_le (T : Finset X) (i : X) : touch A T i ≤ 2*q :=
  (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.degrees i)

lemma areaR (J T : Finset X) : area (R A) J T ≤ 4*q^2 := by
  apply (area_mono (subset_univ _) (subset_univ _) _).trans
  rw [area_R]
  have h := turn_cost A univ univ
  change wt (turns A univ) = wt (tax A) + 2*wt (R A) at h
  rw [turn_total p.plain] at h
  change wt (tax A) + wt (R A) ≤ 4*q^2
  linarith only [h,p.cycles_max,p.tax_low,pow_le_pow_left₀ p.dp.le p.scale.le 2,
    mul_le_mul_of_nonneg_right p.large p.pos.le,p.pos]
lemma areaU (J T : Finset X) : area (U A) J T ≤ 9*q^2 := by
  have he : area (U A) univ univ ≤ ∑ i, ∑ j, (errorGram q A i j)^2 := by
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    rw [U_sq,error_sq]
    change U A i j ≤ _ + U A i j + _
    linarith only [sq_nonneg (R A i j),show
      0 ≤ if i=j then (f q A i)^2 else 0 by split <;> simp [sq_nonneg]]
  linarith only [area_mono (subset_univ J) (subset_univ T) (U A),he,p.gram_bound]

lemma areaSS : area (R A) S S ≤ d*q := by
  have h := p.inside
  rw [area_R]; rw [turn_cost] at h
  linarith only [h,tile_nn (R_nn A) S S]

lemma areaLL : area (R A) (univ \ S) (univ \ S) ≤ (0:ℤ)^2 := by
  rw [area_R,p.clean.zero,p.clean.tax0]; norm_num

lemma b_sq : ∑ i, (touch A S i)^2 ≤ 2*r^2*q^2 := p.norm_small p.scale p.width

lemma F_sq : ∑ i, (reserve q A S i)^2 ≤ 10*r^2*q^2 := p.reserve_sq p.scale p.width

lemma b_total : ∑ i ∈ univ \ S, touch A S i ≤ 2*r*q^2 := by
  rw [restrict_linear p.plain]
  change (∑ i ∈ S, touch A (univ \ S) i) ≤ _
  linarith only [isum_hi (s:=S) (fun i _ => p.touch_le (univ \ S) i),
    mul_le_mul_of_nonneg_right p.width p.pos.le]

lemma row_hole (i : X) :
    row (U A) i ≤ (#S:ℤ) + 2*q + blast A S + tile (line A) S S := by
  have hh := stripe_cut (U A) S i
  have he := stripe_U_cap A S i
  have hc := (outside_blast p.plain p.even p.reg p.clean).2
  have ht := (tile_mono (back_nn A (U_nn A)) (Subset.refl (univ \ S))
    (show {i} ⊆ univ from subset_univ _)).trans hc
  have hs : Sym (back A (U A)) := by
    intro i j
    simp only [back,Pi.sub_apply,U_sym A i j,front_sym p.plain (U_sym A) i j]
  rw [tile_flip hs,tile_single,back,stripe_sub,stripe_front] at ht
  have hz := stripe_U_cap A (A i ∩ (univ \ S)) i
  have hu : (#(A i ∩ (univ \ S)):ℤ) ≤ 2*q :=
    (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.degrees i)
  omega

lemma u_cap (i : X) : row (U A) i ≤ 5*d*q := by
  linarith only [p.row_hole i,p.s_card,p.shock,p.internal p.scale p.width,p.dq,p.pos]

lemma t_cap (i : X) : row (R A) i ≤ 210*d*q := by
  have hs := p.signed i
  rw [← hole_row] at hs
  change _ = _ + row (R A) i at hs
  linarith only [hs,p.u_cap i,(abs_le.mp (p.c_bound i)).1,p.dq,p.pos,
    mul_le_mul_of_nonneg_left (abs_le.mp (p.cap i)).1 p.pos.le]

end Settled

end Full

end
end HMY
