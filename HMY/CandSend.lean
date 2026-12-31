module

public import HMY.CandTransfer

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

namespace Holes
variable (p : Holes q A S)
include p

lemma strong_many (hi : strong q A S i) : 999*q ≤ 1000*touch A (clean A S) i := by
  have he := touch_split A (clean A S) i
  rw [deg_f q A i,hi.1] at he
  have := hi.2.2
  omega

lemma strong_few (hi : strong q A S i) : 1000*touch A S i ≤ q := by
  have hs : S ⊆ univ \ clean A S := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp (clean_out h)).2 hx⟩
  have he : touch A S i ≤ touch A (univ \ clean A S) i :=
    Int.ofNat_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) hs))
  have := hi.2.2; omega

lemma through_clean (hd : Side A D) (hj : strong q A S j) (he : 0 < D i j) :
    touch A (clean A S) i * D i j ≤
      (∑ x ∈ A i ∩ clean A S, line A j (buddy D x)) + pressure A i + 2*pressure A j := by
  have hh (x : X) (hx : x ∈ A i ∩ clean A S) :
      D i j ≤ line A j (buddy D x) + left A (other A D) x j := by
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have hl : row D x = 1 := by
      rcases hd with rfl|rfl
      · exact clean_R hb
      exact clean_U hb
    rw [← single_left hd.nnD hd.symD hl]
    exact p.transmit hd (p.complete (clean_out hb)) hj.1 ha
  have h := isum_lo hh
  rw [sum_add_distrib] at h
  have hc := (weight_mono (fun x => left_nn hd.alt.nnD A x j)
    (show A i ∩ clean A S ⊆ A i from inter_subset_left)).trans (p.cancel_count hd he)
  unfold touch
  linarith only [h,hc]

lemma hub_common (i y : X) :
    ∑ x ∈ A i ∩ clean A S, (if hub A x = y then (1:ℤ) else 0) ≤
      2 + (if i=y then pressure A i else 0) := by
  have hh : (A i ∩ clean A S).filter (fun x => hub A x = y) =
      bunch A S y ∩ A i := by ext; simp [bunch]; tauto
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hh]
  by_cases hy : i=y
  · subst y
    rw [ite_eq_left rfl]
    have h₁ : (#(bunch A S i ∩ A i):ℤ) ≤ groups A S i :=
      Int.ofNat_le.mpr (card_le_card inter_subset_left)
    have h₂ := (p.group_row i).trans (Side.row_bound (Or.inr rfl : Side A (U A)) i)
    omega
  rw [ite_eq_right hy,add_zero]
  exact p.group_common y hy

lemma hub_total (i j : X) :
    ∑ x ∈ A i ∩ clean A S, line A j (hub A x) ≤ 2*touch A S j + pressure A i := by
  have he (x : X) (hx : x ∈ A i ∩ clean A S) :
      line A j (hub A x) = ∑ y ∈ A j ∩ S, if hub A x = y then (1:ℤ) else 0 := by
    rw [sum_ite_eq]
    simp [line,ind,p.in_hubs (mem_inter.mp hx).2]
  rw [sum_congr rfl he,sum_comm]
  have hh := sum_le_sum (s:=A j ∩ S) fun y _ => p.hub_common i y
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq] at hh
  have := pressure_nn A i
  unfold touch
  split at hh <;> omega

lemma no_strong_hole (hi : strong q A S i) (hj : strong q A S j) : U A i j = 0 := by
  have ht := U_nn A i j
  by_contra hn
  have he : 0 < U A i j := by omega
  have hh := p.through_clean (Or.inr rfl) hj he
  change _ ≤ (∑ x ∈ A i ∩ clean A S, line A j (hub A x)) + _ + _ at hh
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ U A i j from he) (touch_nn A (clean A S) i)
  linarith only [hh,h₁,p.hub_total i j,hi.2.1,hj.2.1,p.strong_few hj,p.strong_many hi,p.pos]

end Holes

end Full

end
end HMY
