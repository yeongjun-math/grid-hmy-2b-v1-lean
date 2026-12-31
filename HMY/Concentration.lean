module

public import HMY.Match

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma multihit (hb : Free B) {T Z : Finset X}
    (h : ∀ i ∈ T, ∃ x ∈ B i, ∃ y ∈ B i, x ∈ Z ∧ y ∈ Z ∧ x ≠ y) :
    (#T : ℤ) ≤ (#Z : ℤ)^2 := by
  classical
  have ha (i : X) : ∃ p : X × X, i ∈ T →
      p.1 ∈ B i ∧ p.2 ∈ B i ∧ p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1 ≠ p.2 := by
    by_cases hi : i ∈ T
    · obtain ⟨x,hx,y,hy,e⟩ := h i hi
      exact ⟨(x,y),fun _ => ⟨hx,hy,e⟩⟩
    · exact ⟨(i,i),fun e => False.elim (hi e)⟩
  choose p hp using ha
  have he := card_via (s := T) (t := Z ×ˢ Z) (z := p) (by
    intro i hi j hj e
    have h₁ := hp i hi
    have h₂ := hp j hj
    rw [← e] at h₂
    by_contra hij
    exact h₁.2.2.2.2 (hb.rect hij h₁.1 h₁.2.1 h₂.1 h₂.2.1))
    (fun i hi => mem_product.mpr ⟨(hp i hi).2.2.1,(hp i hi).2.2.2.1⟩)
  rw [card_product] at he
  rw [sq]
  exact_mod_cast he

def heavy (q d : ℤ) (B : Board X X) := univ.filter fun x => q ≤ d * posW q B x
@[simp] lemma mem_heavy {d : ℤ} {x : X} : x ∈ heavy q d B ↔ q ≤ d*posW q B x := by
  simp [heavy]

lemma count_at {s : Finset X} {w : X → ℤ} (hw : ∀ x, 0 ≤ w x)
    {a d : ℤ} (hd : 0 ≤ d) (hs : ∀ x ∈ s, a ≤ d*w x) :
    (#s : ℤ)*a ≤ d*(∑ x, w x) := by
  have he := cost_of_set (w := fun x => d*w x) (fun x => mul_nonneg hd (hw x)) hs
  rwa [← mul_sum] at he

lemma clip_rows (hB : Free B) {w : X → ℤ} (hw : ∀ x, 0 ≤ w x)
    (s : Finset X) (Z : Finset X) {a b d : ℤ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : ∀ x ∈ Z, d*w x ≤ b)
    (hs : ∀ i ∈ s, a ≤ d*(∑ x ∈ B i ∩ Z, w x)) :
    (#s : ℤ)*a ≤ d*(∑ x, w x) + (#s : ℤ)^2*b := by
  let U := fun i => B i ∩ Z
  have ho := weight_overlap (w := fun x => d*w x) (fun x => mul_nonneg hd (hw x)) U s hb
    (by
      intro i _ j _ hij
      have he := isum_hi (w := fun x => d*w x) (s := U i ∩ U j) (a := b)
        (fun x hx => ht x (mem_inter.mp (mem_inter.mp hx).1).2)
      have hc := (card_le_card (inter_subset_inter
        (show U i ⊆ B i from inter_subset_left)
        (show U j ⊆ B j from inter_subset_left))).trans (hB i j hij)
      exact he.trans ((mul_le_mul_of_nonneg_right (by omega : (#(U i ∩ U j) : ℤ) ≤ 1)
        hb).trans (by simp)))
  have he := isum_lo (s := s) (w := fun i => ∑ x ∈ U i, d*w x) (a := a)
    (by intro i hi; rw [← mul_sum]; exact hs i hi)
  have hm := weight_total (fun x => mul_nonneg hd (hw x)) (s.biUnion U)
  conv_rhs at hm => rw [← mul_sum]
  exact he.trans (ho.trans (add_le_add_left hm _))

namespace Bounds
variable (e : Bounds q h B)
include e

lemma heavy_bd {d : ℤ} (hd : 0 ≤ d) : (#(heavy q d B) : ℤ) ≤ 4*d := by
  have he := count_at (s := heavy q d B) (a := q) (pos_nn q B) hd
    (fun _ hx => mem_heavy.mp hx)
  have hp := e.P
  have hq := e.large
  change _ ≤ d * plusMass q B at he
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  nlinarith

/-- Uniform bound for heavy rows on small weights. -/
lemma clipped_bd {T Z : Finset X}
    (hl : ∀ x ∈ Z, 10^6*posW q B x ≤ q)
    (ht : ∀ i ∈ T, q ≤ 50*(∑ x ∈ B i ∩ Z, posW q B x)) :
    #T < 200 := by
  have hq := e.large
  by_contra! he
  obtain ⟨s,hs,hs'⟩ := exists_subset_card_eq he
  have hh := clip_rows e.free (pos_nn q B) s Z (a := 20000*q) (b := q) (d := 10^6)
    (by omega) (by decide) hl (fun i hi => by have := ht i (hs hi); omega)
  rw [hs'] at hh
  have hp := e.P
  unfold plusMass at hp
  omega

lemma few_cp_small {T : Finset X} (ht : ∀ i ∈ T, q ≤ 50*cp q B i)
    (hs : ∀ i ∈ T, ∀ x ∈ B i, 10^6*posW q B x ≤ q) :
    #T < 200 := by
  let Z := univ.filter (fun x => 10^6*posW q B x ≤ q)
  apply e.clipped_bd (Z := Z) (fun _ hx => (mem_filter.mp hx).2)
  intro i hi
  have he : B i ⊆ Z := fun x hx => mem_filter.mpr ⟨mem_univ _,hs i hi x hx⟩
  rw [inter_eq_left.mpr he]
  exact ht i hi

lemma near_full_bd {T : Finset X} (ht : ∀ i ∈ T, 19*q ≤ 20*cp q B i) :
    #T ≤ 10^14 := by
  let Z := heavy q (10^6) B
  let U := T.filter fun i => 2 ≤ #(B i ∩ Z)
  have hu : (#U : ℤ) ≤ (#Z : ℤ)^2 := by
    apply multihit e.free
    intro i hi
    have he := (mem_filter.mp hi).2
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #(B i ∩ Z))
    have := card_erase_add_one hx
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < #((B i ∩ Z).erase x))
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    exact ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,(mem_inter.mp hx).2,
      (mem_inter.mp hy).2,hyx.symm⟩
  have hz : (#Z : ℤ) ≤ 4*10^6 := e.heavy_bd (by decide)
  have h1 : (#Z : ℤ)^2 ≤ (4*10^6:ℤ)^2 := by nlinarith
  have h2 : #(T \ U) < 200 := by
    apply e.clipped_bd (Z := univ \ Z)
    · intro x hx
      have hn : x ∉ heavy q (10^6) B := (mem_sdiff.mp hx).2
      rw [mem_heavy] at hn
      omega
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hc : #(B i ∩ Z) ≤ 1 := by
      by_contra! hh
      exact hn (mem_filter.mpr ⟨hi,by omega⟩)
    have hl := isum_hi (s := B i ∩ Z) (w := fun x => 100*posW q B x)
      (a := 91*q) (fun x _ => by have := e.pos x; have := e.large; omega)
    rw [← mul_sum] at hl
    have hq := e.large
    have hl' : 100*(∑ x ∈ B i ∩ Z, posW q B x) ≤ 91*q := by
      nlinarith only [hl,hq,show (#(B i ∩ Z) : ℤ) ≤ 1 by omega]
    have he : B i ∩ (univ \ Z) = B i \ Z := by ext; simp
    rw [he]
    have hbonus := sum_sdiff (f := posW q B) (s₁ := B i ∩ Z) (s₂ := B i) inter_subset_left
    have hd : B i \ (B i ∩ Z) = B i \ Z := by ext; simp
    rw [hd] at hbonus
    have hx := ht i hi
    unfold cp load at hx
    omega
  have := cut_bound T U
  omega
end Bounds


end
end HMY
