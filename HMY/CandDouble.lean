module

public import HMY.CandParity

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

def leftover (q : ℤ) (T : Finset X) := 2*q^2+10*q-2*(#T:ℤ)
lemma wt_nn (hd : nn D) : 0 ≤ wt D := sum_nonneg fun _ _ => hd.row_nn _

structure Double (q : ℤ) (A : Board X X) (S T : Finset X) : Prop extends Candidate q A where
  reg : defects q A ⊆ S
  slR : Slim (R A) (univ \ S)
  slU : Slim (U A) (univ \ S)
  goodR : T ⊆ far A (R A) (univ \ S)
  goodU : T ⊆ far A (U A) (univ \ S)

namespace Double
variable (p : Double q A S T)
include p

lemma delta : q ≤ leftover q T := by
  unfold leftover
  have he : (#T:ℤ) ≤ Fintype.card X := Int.ofNat_le.mpr (card_le_univ _)
  linarith only [he,p.order,p.pos]

lemma ordinary (hi : i ∈ T) : i ∈ univ \ S := far_mem (p.goodR hi)

lemma contact (hi : i ∈ T) : 1 ≤ stripe (front A (both A)) S i :=
  p.pair_far p.slR p.slU (gap_on p.reg (p.ordinary hi)) (p.goodR hi) (p.goodU hi)

lemma cross : (#T:ℤ) ≤ tile (front A (both A)) S (univ \ S) := by
  have hh := isum_lo (s:=T) fun i hi => p.contact hi
  rw [mul_one] at hh
  rw [tile_flip (front_sym p.plain (both_sym A))]
  exact hh.trans (tile_mono (front_nn _ (both_nn _)) (fun _ hi => p.ordinary hi) (Subset.refl S))

lemma base :
    4*(#T:ℤ) + 2*tile (back A (both A)) S (univ \ S) + tile (both A) S S ≤
      wt (R A) + wt (U A) := by
  have h := wt_partition (both_sym A) S
  rw [back_sub]
  have hh := far_tile (Or.inl rfl) p.goodR
  have ht := far_tile (Or.inr rfl) p.goodU
  rw [show tile (both A) (univ \ S) (univ \ S) =
      tile (R A) (univ \ S) (univ \ S) + tile (U A) (univ \ S) (univ \ S) from
      tile_add _ _ _ _,show wt (both A) = wt (R A) + wt (U A) from wt_add _ _] at h
  linarith only [hh,ht,p.cross,h]

lemma little :
    tile (back A (R A)) S (univ \ S) + tile (R A) S S +
      (∑ i, (f q A i)^2) + q*deficit q A ≤ 2*leftover q T := by
  have hb := p.base
  rw [both,back_add,tile_add,tile_add] at hb
  unfold leftover
  linarith only [hb,p.joint,p.pos,tile_nn (back_nn A (R_nn A)) S (univ \ S),
    tile_nn (back_nn A (U_nn A)) S (univ \ S),tile_nn (U_nn A) S S]

lemma bound_f :
    (∑ i, (f q A i)^2) ≤ 2*leftover q T ∧ q*deficit q A ≤ 2*leftover q T := by
  have hq := mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega)
  have h : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have := p.little
  have := tile_nn (back_nn A (R_nn A)) S (univ \ S)
  have := tile_nn (R_nn A) S S
  omega

lemma small_tax : wt (tax A) ≤ 4*leftover q T := by
  have hv : wt (R A) ≤ 2*q^2+2*q-4 := p.total_R
  have h : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold leftover
  linarith only [h,hv,p.hole_budget,p.base,p.pos,tile_nn (back_nn A (both_nn A)) S (univ \ S),
    tile_nn (both_nn A) S S]

lemma high_terms : 4*(∑ i ∈ high q A, errors A i) ≤
    3*(q+2)*negMass q A + 16*leftover q T := by
  have he := tile_loss (A:=A) (R_nn A) (high_in p.reg) S
  change ∑ i ∈ high q A, errors A i ≤ _ at he
  have hq := mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega)
  have h : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he,hq,h,p.little,p.adj_high p.slR,p.small_tax]

lemma mass_floor : q^2 ≤ 1000*q*gaps q A + 5*leftover q T := by
  have hh (i : X) (hi : i ∈ T) : 2 ≤ stripe (both A) S i + |c q A i| := by
    have hr := (p.slR.far_val (Or.inl rfl) (p.goodR hi)).1
    have hu := (p.slU.far_val (Or.inr rfl) (p.goodU hi)).1
    have he := (p.contact hi).trans (stripe_front_le (both_nn A) _ _ _)
    have h₁ := stripe_cut (R A) S i
    have h₂ := stripe_cut (U A) S i
    rw [hole_row,p.signed,gap_on p.reg (p.ordinary hi),mul_zero] at h₂
    change _ + _ = errors A i at h₁
    rw [both,stripe_add] at he ⊢
    have := stripe_nn (R_nn A) S i
    have := stripe_nn (U_nn A) S i
    rw [abs_eq_max_neg]
    omega
  have hb := isum_lo hh
  rw [sum_add_distrib] at hb
  have h₁ := tile_mono (both_nn A) (show T ⊆ univ \ S from fun _ hi => p.ordinary hi) (Subset.refl S)
  rw [tile_flip (both_sym A) (univ \ S) S] at h₁
  have h₂ := wt_partition (both_sym A) S
  rw [show tile (both A) (univ \ S) (univ \ S) =
      tile (R A) (univ \ S) (univ \ S) + tile (U A) (univ \ S) (univ \ S) from
      tile_add _ _ _ _,show wt (both A) = wt (R A) + wt (U A) from wt_add _ _] at h₂
  have h₃ := (weight_total (fun i => abs_nonneg (c q A i)) T).trans p.c_abs
  have h₄ := mul_nonneg p.pos.le (show 0 ≤ deficit q A by have := p.low; omega)
  have h₅ : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₆ : 0 ≤ gaps q A := sum_nonneg fun _ _ => gap_nn _ _ _
  change (#T:ℤ)*2 ≤ tile (both A) T S + _ at hb
  unfold leftover
  linarith only [hb,h₁,h₂,h₃,h₄,h₅,far_tile (Or.inl rfl) p.goodR,far_tile (Or.inr rfl) p.goodU,
    tile_nn (both_nn A) S S,p.joint,p.pos,mul_nonneg p.pos.le h₆,p.delta,
    show 0 ≤ leftover q T by have := p.delta; have := p.pos; omega,
    show (#T:ℤ) ≤ q^2+q+1 by rw [← p.order]; exact Int.ofNat_le.mpr (card_le_univ _)]

end Double

end Full

end
end HMY
