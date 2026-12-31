module

public import HMY.CandCrossing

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

namespace Framed
variable (p : Framed q A S J)
include p

lemma mixed_near (hx : x ∈ J) (hj : (#J:ℤ) ≤ r) (hd : 0 ≤ d)
    (hc : ∀ i j : X, i ≠ j → (#(A i ∩ A j):ℤ) ≤ d) :
    tile (R A) (S \ A x) (A x) ≤ remCost A S J + 102*r*d*q := by
  have he (i : X) (_ : i ∈ J) : touch A (S \ A x) i * touch A (A x) i ≤ 102*q*d := by
    by_cases hi : i = x
    · subst i
      have h : A x ∩ (S \ A x) = ∅ := by ext; simp
      simp only [touch,h,card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by have := p.pos; omega) hd
    have ha : touch A (S \ A x) i ≤ 102*q :=
      (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.deg_bound i)
    exact mul_le_mul ha (hc i x hi) (touch_nn _ _ _) (by have := p.pos; omega)
  have hh := rem_mixed p.plain J (show S \ A x ⊆ S from sdiff_subset) (p.shield x hx)
  linarith only [hh,isum_hi he,mul_le_mul_of_nonneg_right hj (mul_nonneg hd p.pos.le)]

lemma control (hx : x ∈ J) (hj : (#J:ℤ) ≤ r) (hd : 0 ≤ d)
    (hc : ∀ i j : X, i ≠ j → (#(A i ∩ A j):ℤ) ≤ d) :
    mixed A x ≤ 2*q^2 + 102*q*(blast A S + wt (tax A) + remCost A S J + 102*r*d*q) := by
  let v := fun y => stripe (U A) (A x) y * stripe (R A) (A x) y
  have he (y : X) (_ : y ∈ S \ A x) : v y ≤ 102*q*stripe (R A) (A x) y :=
    mul_le_mul_of_nonneg_right ((stripe_U_cap A (A x) y).trans (p.deg_bound x))
      (stripe_nn (R_nn A) _ _)
  have hh := sum_le_sum he
  rw [← mul_sum,← tile] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left (p.mixed_near hx hj hd hc)
    (show 0 ≤ 102*q by have := p.pos; omega))
  have hs : univ \ S ⊆ univ \ A x := sdiff_subset_sdiff (Subset.refl _) (p.shield x hx)
  have hl := sum_sdiff (f:=v) hs
  have h : (univ \ A x) \ (univ \ S) = S \ A x := by ext; simp [and_comm]
  rw [h] at hl
  change _ + _ = mixed A x at hl
  have hu : ∑ y ∈ univ \ S, v y ≤ 2*q^2+102*q*(blast A S + wt (tax A)) := p.light_mixed x
  linarith only [hu,ht,hl]

end Framed

end Full

end
end HMY
