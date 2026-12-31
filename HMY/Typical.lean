module

public import HMY.Scale

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def typical (q : ℤ) (B : Board X X) (v : X) :=
  (B v ∩ (thin q B \ light q B)).filter fun i =>
    f q B i ≤ 10^21 ∧ cp q B i - posW q B v ≤ 10^21

def potential (q : ℤ) (B : Board X X) (i : X) :=
  univ.filter (fun p => q ≤ 10^24*fullR q B i p)

@[simp] lemma mem_potential {i p : X} :
    p ∈ potential q B i ↔ q ≤ 10^24*fullR q B i p := by simp [potential]

structure Typical (q : ℤ) (B : Board X X) (v i : X) : Prop where
  inc : v ∈ B i
  low : 1 ≤ f q B i
  dark : i ∉ light q B
  cap : f q B i ≤ 10^21
  small : cp q B i - posW q B v ≤ 10^21

lemma as_typical (hs : dual B = B) {i v : X} (hi : i ∈ typical q B v) : Typical q B v i := by
  obtain ⟨h,a,b⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := mem_inter.mp h
  obtain ⟨h2,h3⟩ := mem_sdiff.mp h2
  exact ⟨(sym_mem hs).mp h1,mem_thin.mp h2,h3,a,b⟩

lemma typical_loss (e : Bounds q h B) (v : X) :
    10^21*((#(B v ∩ (thin q B \ light q B)) : ℤ) - #(typical q B v)) ≤ 7*q := by
  let T := B v ∩ (thin q B \ light q B)
  let U := T \ typical q B v
  have he (i : X) (hi : i ∈ U) : (10:ℤ)^21 ≤ posW q B i + (cp q B i - posW q B v) := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have hc := seen_le_cp e.sym q (mem_inter.mp ha).1
    have hl := pos_nn q B i
    have hn : ¬(f q B i ≤ 10^21 ∧ cp q B i - posW q B v ≤ 10^21) :=
      fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    have hf : f q B i ≤ posW q B i := le_max_left _ _
    omega
  have hu := isum_lo he
  rw [sum_add_distrib] at hu
  have ht : U ⊆ B v := sdiff_subset.trans inter_subset_left
  have h1 : ∑ i ∈ U, posW q B i ≤ plusMass q B := weight_total (pos_nn q B) U
  have h2 := mass_sub e.free e.sym q v ht
  have := e.P
  have := e.large
  have hx : (#T : ℤ) ≤ (#U : ℤ) + #(typical q B v) := cut_bound _ _
  change 10^21*((#T : ℤ) - #(typical q B v)) ≤ 7*q
  omega

namespace Typical
variable {v i j p : X}
lemma few (t : Typical q B v i) (hs : dual B = B) : J q B i ≤ 10^21+1 := by
  have := J_seen hs q t.inc
  have := t.small
  omega

lemma short (t : Typical q B v i) (e : Bounds q h B) (w : Large q) :
    100 * cp q B i ≤ 92*q := by
  have := t.small
  have := e.pos v
  have := w.base
  omega

lemma meet (t : Typical q B v i) (u : Typical q B v j) (e : Bounds q h B)
    (hne : i ≠ j) : (#(miss B i ∩ miss B j) : ℤ) ≤ posW q B v + 10^43 := by
  have h0 := e.meet_bound hne t.inc u.inc
  have h1 := t.small
  have h2 := u.small
  have h3 : f q B i * f q B j ≤ (10:ℤ)^21 * 10^21 :=
    mul_le_mul t.cap u.cap (by have := u.low; omega) (by decide)
  have := e.neg v
  unfold posW at *
  omega

lemma witness (t : Typical q B v i) (e : Bounds q h B) (w : Large q) :
    ∃ x ∈ B i, f q B x = 0 ∧ (#(miss B x) : ℤ) ≤ 10^21+10 := by
  obtain ⟨m,hm,hm',ht⟩ := e.good_size i (10^21+10)
  have hf : posW q B i ≤ 10^21 := max_le t.cap (by decide)
  have hl : m*10 ≤ plusMass q B := by
    nlinarith only [hm,hm',hf]
  have := e.P
  have := w.base
  have := t.few e.sym
  have := t.cap
  have := deg_f q B i
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(good q B i (10^21+10)) by omega)
  exact ⟨x,mem_good.mp hx⟩

lemma force (t : Typical q B v i) (e : Bounds q h B) (w : Large q)
    (hp : p ∈ potential q B i) :
    q - 10^26 ≤ r B p i ∧ (#(B p) : ℤ) - 10^27 ≤ r B i p ∧
    (#(B p \ miss B i) : ℤ) ≤ 10^27 := by
  have hq := w.base
  have hn := mem_potential.mp hp
  have hz : 0 < fullR q B i p := by omega
  obtain ⟨m,hm,hm',ht⟩ := e.good_size i (fullR q B i p - 1)
  have hf : posW q B i ≤ 10^21 := max_le t.cap (by decide)
  have h1 : q ≤ 10^25*(fullR q B i p - 1 - posW q B i) := by omega
  have h2 : m*q ≤ 10^25*plusMass q B := by
    linarith only [mul_le_mul_of_nonneg_left h1 hm, hm']
  have h3 : m ≤ 4*10^25 := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    linarith only [h2,e.P,hq]
  have h4 := (e.lift_force (a := fullR q B i p - 1) (by omega : _ < fullR q B i p)).trans
    (fullR_le q B p i)
  have := t.few e.sym
  have := t.cap
  have := deg_f q B i
  have := e.card_hi i
  have he := e.rev (fullR_blank hz)
  have hd := int_sub_card (B p) (miss B i)
  rw [inter_comm, ← sym_r e.sym] at hd
  omega

lemma full_tall (t : Typical q B v i) (e : Bounds q h B) (w : Large q)
    (hp : p ∈ potential q B i) (hf : f q B p = 0) : p ∈ tall q B := by
  have he := (t.force e w hp).1
  have hh := e.miss_hi p
  rw [hf,mul_zero] at hh
  rw [sym_r e.sym] at he
  have := card_le_card (inter_subset_left (s₁ := miss B p) (s₂ := B i))
  have := w.base
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma shared (t : Typical q B v i) (u : Typical q B v j) (e : Bounds q h B) (w : Large q)
    (hne : i ≠ j) (hp : p ∈ potential q B i) (hp' : p ∈ potential q B j) :
    p ∈ heavy q 16 B := by
  have ht := (t.force e w hp).2.2
  have hu := (u.force e w hp').2.2
  have he : B p \ (miss B i ∩ miss B j) ⊆ (B p \ miss B i) ∪ (B p \ miss B j) := by
    intro x hx
    simp only [mem_sdiff,mem_inter,mem_union] at hx ⊢
    grind
  have := card_le_card he
  have := card_union_le (B p \ miss B i) (B p \ miss B j)
  have := cut_bound (B p) (miss B i ∩ miss B j)
  have := t.meet u e hne
  have := deg_f q B p
  have := e.pos v
  have := w.base
  rw [mem_heavy]
  unfold posW at *
  omega
end Typical


end
end HMY
