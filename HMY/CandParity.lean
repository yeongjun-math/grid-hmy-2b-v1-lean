module

public import HMY.CandTile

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

lemma far_mem (hi : i ∈ far A D L) : i ∈ L := (mem_filter.mp hi).1

lemma Slim.far_val (h : Slim D L) (hd : Side A D) (hi : i ∈ far A D L) :
    stripe D L i = 1 ∧ ∀ j ∈ L, j ∈ A i → D i j = 0 := by
  obtain ⟨hi',l,hl,hn,he⟩ := mem_filter.mp hi
  constructor
  · have := stripe_single hd.nnD hl i
    have hh : stripe D L i ≤ 1 := h i hi'
    omega
  intro j hj ha
  have h₀ := hd.nnD i j
  by_contra hh
  have ht := h.unique hd.nnD hi' hj hl (by omega) he
  exact hn (ht ▸ ha)

lemma far_size (hd : Side A D) (ht : T ⊆ far A D L) :
    (#T:ℤ) ≤ tile (back A D) L L := by
  have hh (i : X) (hi : i ∈ T) : 1 ≤ stripe (back A D) L i := by
    obtain ⟨_,j,hj,ha,he⟩ := mem_filter.mp (ht hi)
    have := stripe_single (back_nn A hd.nnD) hj i
    rw [back_off ha] at this
    omega
  have he := isum_lo hh
  rw [mul_one] at he
  exact he.trans (tile_mono (back_nn A hd.nnD) (fun i hi => far_mem (ht hi)) (Subset.refl L))

lemma far_tile (hd : Side A D) (ht : T ⊆ far A D L) :
    (#T:ℤ) ≤ tile D L L := by
  have he := far_size hd ht
  rw [back_sub] at he
  linarith only [he,tile_nn (front_nn A hd.nnD) L L]

lemma gap_on (h : defects q A ⊆ S) (hi : i ∈ univ \ S) : f q A i = 0 := by
  by_contra hn; exact (mem_sdiff.mp hi).2 (h (mem_filter.mpr ⟨mem_univ _,hn⟩))

lemma high_in (h : defects q A ⊆ S) : high q A ⊆ S := by
  intro i hi
  exact h (mem_filter.mpr ⟨mem_univ _,(mem_high.mp hi).ne⟩)

namespace Candidate
variable (p : Candidate q A)
include p

lemma odd_pair (hi : f q A i = 0) :
    ∃ j ∈ A i, 0 < R A i j ∨ 0 < U A i j := by
  by_contra! hn
  have hh (j : X) (hj : j ∈ A i) : (#(A i ∩ A j):ℤ) = 1 := by
    have e : i ≠ j := fun he => p.plain.diag i (he.symm ▸ hj)
    rw [meet_signed,ite_eq_right e]
    have ht := hn j hj
    have := R_nn A i j
    have := U_nn A i j
    unfold U at *
    omega
  obtain ⟨m,hm⟩ := degree_even_on p.sym (A i) (fun j _ => p.plain.diag j)
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,deg_f q A i,hi,mul_one] at hm
  have := p.even
  omega

lemma pair_far (hr : Slim (R A) (univ \ S)) (hu : Slim (U A) (univ \ S))
    (hi : f q A i = 0) (hi₁ : i ∈ far A (R A) (univ \ S))
    (hi₂ : i ∈ far A (U A) (univ \ S)) :
    1 ≤ stripe (front A (both A)) S i := by
  have hc := (hr.far_val (Or.inl rfl) hi₁).2
  have hd := (hu.far_val (Or.inr rfl) hi₂).2
  obtain ⟨j,hj,he⟩ := p.odd_pair hi
  have hs : j ∈ S := by
    by_contra hn
    have hh : j ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hn⟩
    rw [hc j hh hj,hd j hh hj] at he
    omega
  have h₁ := R_nn A i j
  have h₂ := U_nn A i j
  apply le_trans _ (stripe_single (front_nn A (both_nn A)) hs i)
  rw [front_on hj,both,Pi.add_apply,Pi.add_apply]
  omega

lemma joint :
    wt (R A) + wt (U A) + (∑ i, (f q A i)^2) + q*deficit q A ≤ 4*q^2+13*q := by
  have hh : wt (R A) ≤ 2*(q+1-deficit q A)*(q-1) + 4*(q-1) :=
    (le_add_of_nonneg_left (Int.natCast_nonneg (#(repeated A)))).trans p.repeat_budget
  have hu := p.simple_budget
  unfold wt at *
  simp_rw [hole_row]
  linarith only [hu,hh,p.highF,mul_nonneg (show 0 ≤ q-2 by have := p.large; omega)
    (show 0 ≤ deficit q A by have := p.low; omega),p.large]

lemma hole_budget :
    2*wt (U A) + 2*(∑ i, (f q A i)^2) + wt (tax A) ≤ 4*q^2+16*q := by
  unfold wt
  simp_rw [hole_row]
  rw [← mul_add]
  exact p.holes_upper

lemma adj_high (h : Slim (R A) L) :
    4*tile (front A (R A)) (high q A) L ≤ 3*(q+2)*negMass q A + 2*wt (tax A) := by
  have hh := sum_le_sum (s:=high q A) fun i _ => p.adj_repeat h i
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have he (i : X) (hi : i ∈ high q A) : (#(A i):ℤ) ≤ (q+2)*negW q A i := by
    have hu := mem_high.mp hi
    have hn : 1 ≤ negW q A i := by unfold negW; omega
    have ht := mul_le_mul_of_nonneg_left hn (show 0 ≤ q+1 by have := p.pos; omega)
    rw [deg_f q A i]
    unfold negW at *
    rw [max_eq_left (by omega : 0 ≤ - f q A i)] at *
    linarith only [ht]
  have hv := sum_le_sum he
  rw [← mul_sum,neg_on] at hv
  have hz := weight_total (nn.row_nn (tax_nn A)) (high q A)
  simp_rw [tile,stripe_front,stripe,wt]
  unfold row tax at hz
  unfold tax row
  linarith only [hz,hv,hh]

end Candidate

end Full

end
end HMY
