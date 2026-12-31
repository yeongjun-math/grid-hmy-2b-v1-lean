module

public import HMY.CandCleanLoad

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

/-- Count common neighbors outside Z on repeated ordered pairs inside Z.
For a good outside vertex with at most one neighbor in Z the contribution
is zero. For all other vertices charge the exact opposite-pair identity. -/
def internal (A : Board X X) (Z : Finset X) : Wt X := fun i j =>
  ind Z i * (ind Z j * R A i j)
def abnormal (A : Board X X) (Z : Finset X) :=
  univ.filter fun i => 2 ≤ touch A Z i
def traffic (A : Board X X) (Z : Finset X) (i : X) :=
  ∑ a ∈ A i ∩ Z, ∑ b ∈ A i ∩ Z, R A a b

lemma box_sub (A : Board X X) (Z : Finset X) (i : X) :
    box A (internal A Z) i = traffic A Z i := by
  unfold box internal traffic
  simp_rw [← mul_sum,inc_sum]

lemma traffic_nn (A : Board X X) (Z : Finset X) (i : X) : 0 ≤ traffic A Z i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => R_nn A _ _

lemma traffic_off (hi : i ∉ abnormal A Z) : traffic A Z i = 0 := by
  have hl : #(A i ∩ Z) ≤ 1 := by
    by_contra! hh
    exact hi (mem_filter.mpr ⟨mem_univ _,by unfold touch; omega⟩)
  unfold traffic
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
    rw [card_le_one.mp hl x hx y hy,refl_R]

lemma traffic_le (A : Board X X) (Z : Finset X) (i : X) :
    traffic A Z i ≤ box A (R A) i :=
  tile_mono (R_nn A) inter_subset_left inter_subset_left

namespace Candidate
variable (p : Candidate q A)
include p

lemma traffic_sum (Z T : Finset X) :
    ∑ i ∈ T, traffic A Z i =
      ∑ a ∈ Z, ∑ b ∈ Z, R A a b * (#((A a ∩ A b) ∩ T):ℤ) := by
  simp_rw [← box_sub,p.exchange,internal,mul_assoc,← mul_sum,inc_sum,univ_inter]

lemma traffic_cap (Z T : Finset X) :
    ∑ i ∈ T, traffic A Z i ≤ wt (tax A) + 2*tile (R A) T univ := by
  have hh (i : X) (_ : i ∈ T) : traffic A Z i ≤ row (tax A) i + 2*row (R A) i := by
    apply (traffic_le A Z i).trans
    rw [p.opposite,row,row,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold tax; linarith
  have h := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum] at h
  exact h.trans (add_le_add_left (tile_le (tax_nn A) T univ) _)

lemma traffic_order (Z T : Finset X) : ∑ i ∈ T, pairs (touch A Z i) ≤
    ∑ i ∈ T, traffic A Z i + ∑ a ∈ Z, ∑ b ∈ Z, (R A a b - 1)^2 := by
  rw [restrict_pairs p.plain,p.traffic_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  by_cases he : a=b
  · subst b
    simp
  rw [ite_eq_right he,sub_zero]
  by_cases hr : R A a b = 0
  · have h := (Int.ofNat_le.mpr (card_le_card
      (show A a ∩ A b ∩ T ⊆ A a ∩ A b from inter_subset_left))).trans (R_le he)
    rw [hr] at *
    linarith only [h]
  have ht := R_nn A a b
  linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ R A a b by omega)
    (Int.natCast_nonneg (#((A a ∩ A b) ∩ T))),sq_nonneg (R A a b-1)]


lemma meet_floor (Z : Finset X) : 2*(#Z:ℤ)^2 ≤
    (∑ i ∈ univ \ Z, pairs (touch A Z i)) + (∑ i ∈ Z, (touch A Z i)^2)
    + 2*∑ a ∈ Z, ∑ b ∈ Z, (R A a b - 1)^2 := by
  have he (a : X) (_ : a ∈ Z) (b : X) (_ : b ∈ Z) :
      2 ≤ ((#(A a ∩ A b):ℤ) - if a=b then (#(A a):ℤ) else 0) + 2*(R A a b - 1)^2 := by
    by_cases h : a=b
    · subst b; simp
    rw [ite_eq_right h,sub_zero]
    by_cases hr : 0 < R A a b
    · rw [R_eq hr]
      linarith only [hr,sq_nonneg (R A a b-1)]
    have := R_nn A a b
    rw [show R A a b = 0 by omega]
    linarith only [Int.natCast_nonneg (#(A a ∩ A b))]
  have h := sum_le_sum fun a ha => sum_le_sum (he a ha)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h
  have ht := restrict_pairs p.plain Z univ
  simp only [inter_univ] at ht
  have hh := sum_sdiff (s₁:=Z) (s₂:=univ) (f:=fun i => pairs (touch A Z i)) (subset_univ _)
  have hl : ∑ i ∈ Z, pairs (touch A Z i) ≤ ∑ i ∈ Z, (touch A Z i)^2 := by
    apply sum_le_sum
    intro i _
    unfold pairs; linarith only [touch_nn A Z i]
  linarith only [h,ht,hh,hl]

end Candidate

end Full

end
end HMY
