module

public import HMY.LiftClose

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

namespace Tight
variable (p : Tight q C)
include p

lemma shield_card (hd : Close q C D) : 100*(#(shield q C D):ℤ) ≤ q := by
  have hl := cost_of_set (s := long q (rot C D)) (a := q)
    (w := fun i => 10*size (rot C D) i)
    (fun i => mul_nonneg (by norm_num) (size_lo _ _))
    (fun i hi => le_of_lt (mem_filter.mp hi).2)
  rw [← mul_sum,← vol] at hl
  have hh := hd.small
  have hq := p.pos
  have hc : 1000*(#(long q (rot C D)):ℤ) ≤ q := by
    apply (mul_le_mul_iff_left₀ hq).mp
    linarith only [hl,hh,sq_nonneg q]
  have ht := p.many_hits (T := loud (rot C D)) (by
    have := loud_card (rot C D)
    omega)
  have := hd.few
  have := card_union_le (long q (rot C D)) (busy q C (loud (rot C D)))
  have := card_union_le (off D) (long q (rot C D) ∪ busy q C (loud (rot C D)))
  unfold shield
  omega

lemma outside_row (hi : i ∉ shield q C D) : row D i = 2 :=
  not_off (fun h => hi (mem_union_left _ h))

lemma pick_quiet (hd : Close q C D) (hi : i ∉ shield q C D) (hj : j ∉ shield q C D) :
    ∃ x ∈ C i, x ∉ loud (rot C D) ∧ x ∉ off D ∧ x ∉ obstacle C D j ∧
      x ∉ Lift.touching C i (nz (rot C D) j) := by
  let B := loud (rot C D)
  let T := Lift.touching C i (nz (rot C D) j)
  have hb : 10*(#(C i ∩ B):ℤ) ≤ q := le_of_not_gt fun h =>
    hi (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hn : 10*size (rot C D) j ≤ q := le_of_not_gt fun h =>
    hj (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have ht : 2*(#T:ℤ) ≤ q := by
    have := p.touching i (nz (rot C D) j)
    have := nz_card (rot C D) j
    unfold T
    omega
  by_contra! he
  have hs : C i ⊆ (C i ∩ B) ∪ (off D ∪ (obstacle C D j ∪ T)) := by
    intro x hx
    by_cases h1 : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h1⟩)
    apply mem_union_right
    by_cases h2 : x ∈ off D
    · exact mem_union_left _ h2
    apply mem_union_right
    by_cases h3 : x ∈ obstacle C D j
    · exact mem_union_left _ h3
    exact mem_union_right _ (he x hx h1 h2 h3)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le (obstacle C D j) T
  have := card_union_le (off D) (obstacle C D j ∪ T)
  have := hd.few
  have := p.obstacle_card hd.bound j
  have := p.deg i
  have := p.large
  omega

/-- A nonzero in an unshielded row and column is detected at
an isolated neighbour by applying the commutator once more. -/
lemma shielded (hd : Close q C D) (hi : i ∉ shield q C D) (hj : j ∉ shield q C D) :
    rot C D i j = 0 := by
  obtain ⟨x,hx,hb,he,ho,ht⟩ := p.pick_quiet hd hi hj
  have hh := p.quiet hd.sym ((p.outside_row hj).trans (not_off he).symm) ho
  have h₁ : left C (rot C D) j x = 0 := by
    apply sum_eq_zero
    intro t _
    rw [skew,not_loud hb,neg_zero]
  have h₂ : left C (rot C D) x j = rot C D i j := by
    apply sum_eq_single_of_mem i (p.swap hx)
    intro t hm hn
    by_contra he'
    have hp : t ∈ nz (rot C D) j := by
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [skew]; omega⟩
    exact not_touch ht hx hp hn (p.swap hm)
  rw [rot,h₁,h₂] at hh
  omega

lemma alone_card (hs : 100*(#S:ℤ) ≤ q) (i : X) : q ≤ 2*(#(alone C S i):ℤ) := by
  have h := cut_bound (C i) (S ∪ Lift.touching C i S)
  rw [p.deg] at h
  have := card_union_le S (Lift.touching C i S)
  have := p.touching i S
  unfold alone
  omega

lemma alone_pick (hs : 100*(#S:ℤ) ≤ q) (i : X) (ht : #T ≤ 200) :
    ∃ x ∈ alone C S i, x ∉ T := by
  have hn : ¬alone C S i ⊆ T := by
    intro h
    have := card_le_card h
    have := p.alone_card hs i
    have := p.large
    omega
  exact not_subset.mp hn

lemma lone_mem (hx : x ∈ alone C S i) : i ∈ C x ∧ x ∉ S ∧
    ∀ j ∈ S, j ∈ C x → j=i := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  rw [mem_union] at hn
  refine ⟨p.swap hx,fun h => hn (Or.inl h),fun j hj ht => ?_⟩
  by_contra he
  exact not_touch (fun h => hn (Or.inr h)) hx hj he (p.swap ht)

end Tight

end Lift

end
end HMY
