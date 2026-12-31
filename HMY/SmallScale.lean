module

public import HMY.Supply

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def middle (q K : ℤ) (B : Board X X) :=
  univ.filter fun p => q ≤ 16*K*posW q B p
def busy (q : ℤ) (B : Board X X) := univ.filter fun z => q ≤ 8*cp q B z

structure PeakAt (q K : ℤ) (B : Board X X) (i : X) : Prop where
  att : f q B i = K
  pos : 10^7 ≤ K
  cap : ∀ z, posW q B z ≤ K

structure SmallScale (q h K : ℤ) (G B : Board X X) : Prop where
  s : Sparse q h G B
  cap : ∀ z, posW q B z ≤ K
  base : 10^7 ≤ K
  square : K^2 ≤ 10^12*q

namespace SmallScale
variable {K : ℤ} (a : SmallScale q h K G B) {i j p : X}
include a

lemma K_small : 10^6*K ≤ q := by
  have := a.s.w.base
  have := a.square
  by_contra! h
  have h1 : q^2 < (10^6*K)^2 := by nlinarith
  nlinarith

lemma busy_bd : #(busy q B) < 200 := by
  apply a.s.e.few_cp_small
  · intro t ht
    have := (mem_filter.mp ht).2
    have := cp_nn q B t
    omega
  · intro i _ x _
    have := a.cap x
    have := a.K_small
    omega

lemma middle_bd : (#(middle q K B) : ℤ) ≤ 50*K := by
  have hp := a.s.e.P
  have hq := a.s.w.base
  have hk := a.base
  have ht := count_at (s := middle q K B) (pos_nn q B) (a := q)
    (show 0 ≤ 16*K by omega) (fun _ h => (mem_filter.mp h).2)
  change _ ≤ 16*K*plusMass q B at ht
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  nlinarith

lemma small_loss (i : X) :
    (#(pool q B i \ (middle q K B ∪ busy q B)) : ℤ) ≤ 101*(#(busy q B) : ℤ) := by
  have hq := a.s.w.base
  have hk := a.K_small
  apply a.s.local_change (i := i)
  · intro hi
    exact (mem_pool.mp (mem_sdiff.mp hi).1).1 rfl
  · exact fun p h => a.s.pool_blank (mem_sdiff.mp h).1
  · intro p hp z hz hn
    obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
    obtain ⟨hz,ho'⟩ := mem_sdiff.mp hz
    simp only [mem_union,middle,busy,mem_filter,mem_univ,true_and,not_or,not_le] at ho ho'
    apply a.s.no_join hp hz hn
    have ht : 16*(posW q B p * posW q B z) ≤ q := by
      linarith only [ho.1,mul_le_mul_of_nonneg_left (a.cap z) (pos_nn q B p)]
    have hi : q+1-K ≤ (#(B i) : ℤ) := by
      have := a.cap i
      unfold posW f at this
      omega
    omega
  · intro p hp x hx he y
    obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
    simp only [mem_union,middle,busy,mem_filter,mem_univ,true_and,not_or,not_le] at ho
    simp only [busy,mem_filter,mem_univ,true_and,not_le] at he
    apply a.s.no_walk hp hx
    have ht : 16*(posW q B x * posW q B p) ≤ q := by
      linarith only [ho.1,mul_le_mul_of_nonneg_right (a.cap x) (pos_nn q B p)]
    omega

lemma middle_supply (hi : 0 < f q B i) :
    f q B i - 120000 ≤ (#(pool q B i ∩ middle q K B) : ℤ) := by
  have ha := a.small_loss i
  have hb := a.busy_bd
  have hc := a.s.supply hi
  have hh : (#(pool q B i \ middle q K B) : ℤ) ≤
      (#(pool q B i \ (middle q K B ∪ busy q B)) : ℤ) + #(busy q B) := by
    apply cover_card
    intro x hx
    simp only [mem_sdiff,mem_union] at hx ⊢
    grind
  have := int_sub_card (pool q B i) (middle q K B)
  omega

lemma hit (hi : i ∈ middle q K B) :
    q ≤ 16*K^2 ∧ K ≤ 16*10^12 * f q B i ∧ 0 < f q B i := by
  have hq := a.s.w.base
  have hk := a.base
  have he := (mem_filter.mp hi).2
  have hf : 0 < f q B i := by
    by_contra! hh
    rw [posW,max_eq_right hh,mul_zero] at he
    omega
  rw [posW,max_eq_left hf.le] at he
  refine ⟨?_,?_,hf⟩
  · have hm := a.cap i
    rw [posW,max_eq_left hf.le] at hm
    nlinarith
  · apply le_of_mul_le_mul_left _ (show 0 < K by omega)
    linarith only [a.square,he]

lemma many_middle (hi : i ∈ middle q K B) :
    K ≤ 32*10^12 * (#(pool q B i ∩ middle q K B) : ℤ) := by
  obtain ⟨h₁,h₂,h₃⟩ := a.hit hi
  have hm : 10^90 ≤ K := by
    by_contra! hx
    nlinarith only [a.s.w.base,h₁,hx,a.base]
  have := a.middle_supply h₃
  omega

lemma shared_bound {y : X} (hne : i ≠ j) (hi : y ∈ B i) (hj : y ∈ B j) :
    #(pool q B i ∩ pool q B j) < 10^13 := by
  let D := miss B i ∩ miss B j
  have hm : (#D : ℤ) ≤ 2*10^12*q := by
    have hh := a.s.meet_rough hne hi hj
    have hq := a.s.w.base
    have ht := mul_le_mul (a.cap i) (a.cap j) (pos_nn q B j) (by have := a.base; omega)
    have hs := a.square
    have := a.s.e.P
    have := cp_total q B i
    have := cp_total q B j
    unfold D
    linarith
  by_contra! hn
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hn
  have ht (p : X) (hp : p ∈ s) : 99*q ≤ 100*(#(D ∩ B p) : ℤ) :=
    a.s.shared_pool (mem_inter.mp (hs hp)).1 (mem_inter.mp (hs hp)).2
  have hu := overlap (fun p => D ∩ B p) s (b := 1) (by decide) (by
    intro p _ z _ hpz
    have he := (card_le_card (inter_subset_inter
      (show D ∩ B p ⊆ B p from inter_subset_right)
      (show D ∩ B z ⊆ B z from inter_subset_right))).trans (a.s.e.free p z hpz)
    exact_mod_cast he)
  have h₁ : s.biUnion (fun p => D ∩ B p) ⊆ D := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp he).1
  have := card_le_card h₁
  have h₂ := isum_lo ht
  rw [← mul_sum,hc] at h₂
  rw [hc] at hu
  have := a.s.w.base
  omega
end SmallScale


end
end HMY
