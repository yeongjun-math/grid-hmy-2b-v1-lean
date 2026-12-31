module

public import HMY.Sparse

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def pool (q : ℤ) (B : Board X X) (i : X) :=
  univ.filter fun p => p ≠ i ∧ 999*q ≤ 1000*fullR q B i p

@[simp] lemma mem_pool {i p : X} : p ∈ pool q B i ↔
    p ≠ i ∧ 999*q ≤ 1000*fullR q B i p := by simp [pool]

namespace Sparse
variable (a : Sparse q h G B) {i j p z : X}
include a

lemma pool_high (hp : p ∈ pool q B i) : 999*q ≤ 1000*r B i p := by
  have := (mem_pool.mp hp).2
  have := fullR_le q B i p
  omega

lemma pool_blank (hp : p ∈ pool q B i) : p ∉ B i := by
  have := (mem_pool.mp hp).2
  have := a.w.base
  exact fullR_blank (q := q) (by omega)

/-- The cover has small total unused capacity even if the deficiency is linear. -/
lemma supply (hi : 0 < f q B i) :
    f q B i - 90000 ≤ (#(pool q B i) : ℤ) := by
  obtain ⟨x,hx,hf,hd⟩ := a.good_cheap i
  rw [posW,max_eq_left hi.le] at hd
  have hq := a.w.base
  have hm := fullR_sum_bound a.e.free q hx (by rwa [a.e.sym])
  rw [a.e.sym] at hm
  have hl := (a.e.full_lo i).trans hm
  have hr (p : X) : fullR q B i p ≤ q+4 :=
    (fullR_big_set a.e.sym).trans (a.e.card_hi p)
  have hu := hl.trans (isum_hi (fun p _ => hr p))
  have hcap := a.e.pos i
  rw [posW,max_eq_left hi.le] at hcap
  have hs : f q B i - 9 ≤ (#(miss B x) : ℤ) := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    linarith only [hu,hd,hq,hcap]
  let T := miss B x \ insert i (pool q B i)
  have ht : T ⊆ miss B x := sdiff_subset
  have he (p : X) (hp : p ∈ T) : q ≤ 1000*(q+4-fullR q B i p) := by
    have h := (mem_sdiff.mp hp).2
    simp only [mem_insert,mem_pool,not_or,not_and] at h
    have := h.2 h.1
    omega
  have hc := isum_lo he
  rw [← mul_sum] at hc
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun p => q+4-fullR q B i p)
    ht (fun p _ _ => sub_nonneg.mpr (hr p))
  rw [sum_sub_distrib (s := miss B x),sum_const,nsmul_eq_mul] at hh
  have hh' := mul_le_mul_of_nonneg_right hd (show 0 ≤ q+4 by omega)
  have hm' : (#T : ℤ) ≤ 60000 := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    linarith only [hc,hh,hh',hl,hq,hcap]
  have ht' : (#(miss B x) : ℤ) ≤ (#T : ℤ) + #(insert i (pool q B i)) := cut_bound _ _
  have := card_insert_le i (pool q B i)
  omega

lemma pool_reverse (hp : p ∈ pool q B i) : 1000*((#(B i) : ℤ) - r B p i) ≤ q+4000 := by
  have := a.e.rev (a.pool_blank hp)
  have := a.pool_high hp
  have := a.e.card_hi p
  omega

lemma pool_inter (hp : p ∈ pool q B i) (hz : z ∈ pool q B i) :
    1000*(#(B i) : ℤ)-2*q-8000 ≤ 1000*(#(miss B p ∩ miss B z) : ℤ) := by
  have h₁ := a.pool_reverse hp
  have h₂ := a.pool_reverse hz
  rw [sym_r a.e.sym] at h₁ h₂
  have := two_in (show miss B p ∩ B i ⊆ B i from inter_subset_right)
    (show miss B z ∩ B i ⊆ B i from inter_subset_right)
  have := card_le_card (inter_subset_inter (show miss B p ∩ B i ⊆ miss B p from inter_subset_left)
    (show miss B z ∩ B i ⊆ miss B z from inter_subset_left))
  omega

lemma shared_pool (hi : p ∈ pool q B i) (hj : p ∈ pool q B j) :
    99*q ≤ 100*(#((miss B i ∩ miss B j) ∩ B p) : ℤ) := by
  have h₁ := a.pool_high hi
  have h₂ := a.pool_high hj
  rw [sym_r a.e.sym] at h₁ h₂
  have := two_in (show miss B i ∩ B p ⊆ B p from inter_subset_right)
    (show miss B j ∩ B p ⊆ B p from inter_subset_right)
  have he : (miss B i ∩ B p) ∩ (miss B j ∩ B p) ⊆ (miss B i ∩ miss B j) ∩ B p := by
    intro t ht
    simp only [mem_inter] at ht ⊢
    grind
  have := card_le_card he
  have := a.e.card_hi p
  have := a.w.base
  omega

lemma meet_rough {y : X} (hne : i ≠ j) (hi : y ∈ B i) (hj : y ∈ B j) :
    (#(miss B i ∩ miss B j) : ℤ) ≤
      14 + posW q B i * posW q B j + cp q B i + cp q B j := by
  have hh := a.e.meet_bound hne hi hj
  have := a.e.neg y
  have hi' := a.e.neg i
  have hj' := a.e.neg j
  have hu : f q B i * f q B j ≤ posW q B i * posW q B j + 9 := by
    unfold posW
    rcases le_total 0 (f q B i) with h|h <;> rcases le_total 0 (f q B j) with e|e
    · rw [max_eq_left h,max_eq_left e]; omega
    · rw [max_eq_left h,max_eq_right e]; nlinarith
    · rw [max_eq_right h,max_eq_left e]; nlinarith
    · rw [max_eq_right h,max_eq_right e]; nlinarith
  omega

lemma no_join (hp : p ∈ pool q B i) (hz : z ∈ pool q B i) (hne : p ≠ z)
    (hl : 1000*(14 + posW q B p * posW q B z + cp q B p + cp q B z) <
      1000*(#(B i) : ℤ) - 2*q-8000) : B p ∩ B z = ∅ := by
  by_contra hh
  obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp hh
  have := a.meet_rough hne (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have := a.pool_inter hp hz
  omega

lemma no_walk (hp : p ∈ pool q B i) {x y : X} (hx : x ∈ B i)
    (hl : 1000*(10 + posW q B x*posW q B p + cp q B x + cp q B p) < 999*q)
    (hy : x ∈ B y) (he : p ∈ B y) : False := by
  have hh := a.e.cancel (a.pool_blank hp) hx hy he
  have ht := a.pool_high hp
  have hi' := a.e.neg x
  have hj' := a.e.neg p
  have hu : f q B x * f q B p ≤ posW q B x * posW q B p + 9 := by
    unfold posW
    rcases le_total 0 (f q B x) with h|h <;> rcases le_total 0 (f q B p) with e|e
    · rw [max_eq_left h,max_eq_left e]; omega
    · rw [max_eq_left h,max_eq_right e]; nlinarith
    · rw [max_eq_right h,max_eq_left e]; nlinarith
    · rw [max_eq_right h,max_eq_right e]; nlinarith
  omega
end Sparse


end
end HMY
