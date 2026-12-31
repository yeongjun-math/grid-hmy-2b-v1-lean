module

public import HMY.CandLayers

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

lemma integrate_nat (T : Finset X) (v g : X → ℤ) (_he : 0 ≤ e)
    (hv : ∀ i ∈ T, 0 ≤ v i) (hb : ∀ i ∈ T, v i ≤ e) :
    (∑ k ∈ range e.toNat, ∑ i ∈ T.filter (fun i => (k:ℤ) < v i), g i) =
      ∑ i ∈ T, v i*g i := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have hx : (range e.toNat).filter (fun k : ℕ => (k:ℤ) < v i) = range (v i).toNat := by
    ext k
    simp only [mem_filter,mem_range]
    have := hv i hi
    have := hb i hi
    omega
  rw [hx,sum_const,nsmul_eq_mul,card_range,Int.toNat_of_nonneg (hv i hi)]

namespace Holes
variable (p : Holes q A S)
include p

lemma weighted (h : J ⊆ S) (hn : Root q n) (hm : 0 ≤ e)
    (hf : ∀ i ∈ J, reserve q A S i ≤ e) :
    ∑ i ∈ J, reserve q A S i * stripe (U A) (univ \ S) i ≤
      e * ((#S:ℤ) + 4*q + tile (R A) (univ \ S) S + #(alone A S) + q*(n+2)) +
      (q+1)*∑ i ∈ J, reserve q A S i := by
  let L := univ \ S
  let B := (#S:ℤ) + 4*q + tile (R A) L S + #(alone A S) + q*(n+2)
  let V := fun i => reserve q A S i
  let F := fun k : ℕ => J.filter (fun i => (k:ℤ) < V i)
  have ht (k : ℕ) (_ : k ∈ range e.toNat) :
      (∑ i ∈ F k, stripe (U A) L i) ≤ B + (q+1)*(∑ _ ∈ F k, (1:ℤ)) := by
    change tile (U A) (F k) L ≤ _
    rw [tile_flip (U_sym A),sum_const,nsmul_eq_mul,mul_one]
    have hh := p.level_bound (show F k ⊆ S from (filter_subset _ _).trans h) hn
    unfold B L
    linarith only [hh,p.top]
  have he := sum_le_sum ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Int.toNat_of_nonneg hm,← mul_sum,
    integrate_nat J V _ hm (fun i _ => p.roomy i) hf,
    integrate_nat J V _ hm (fun i _ => p.roomy i) hf] at he
  simp only [mul_one] at he
  exact he

lemma weighted_inside (hs : (#S:ℤ) ≤ 3*q) (hj : J ⊆ S) (ht : T ⊆ S \ J) :
    2*(∑ i ∈ J, reserve q A S i * stripe (U A) S i) ≤
      (q+1)*(tile (U A) S S - tile (U A) T T) + 6*q*∑ i ∈ J, reserve q A S i := by
  have hh (i : X) (_ : i ∈ J) : reserve q A S i * stripe (U A) S i ≤
      (q+1)*stripe (U A) (S \ J) i + 3*q*reserve q A S i := by
    have hu : stripe (U A) J i ≤ 3*q := by
      have ht := isum_hi (s:=J) fun x _ => unit_U A i x
      rw [mul_one] at ht
      exact ht.trans ((Int.ofNat_le.mpr (card_le_card hj)).trans hs)
    have hz : stripe (U A) (S \ J) i + stripe (U A) J i = stripe (U A) S i := sum_sdiff hj
    rw [← hz,mul_add,mul_comm (3*q)]
    exact add_le_add (mul_le_mul_of_nonneg_right (reserve_le q A S i) (stripe_nn (U_nn A) _ _))
      (mul_le_mul_of_nonneg_left hu (p.roomy i))
  have he := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← mul_sum,← tile] at he
  have hb : 2*tile (U A) J (S \ J) ≤ tile (U A) S S - tile (U A) T T := by
    linarith only [tile_subcut (U A) hj S,tile_subsplit (U_sym A) hj (S \ J),
      tile_subsplit (U_sym A) hj J,tile_flip (U_sym A) (S \ J) J,
      tile_mono (U_nn A) ht ht,tile_nn (U_nn A) J J]
  linarith only [he,mul_le_mul_of_nonneg_left hb (show 0 ≤ q+1 by have := p.pos; omega)]

end Holes

end Full

end
end HMY
