module

public import HMY.Concentration

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def good (q : ℤ) (B : Board X X) (i : X) (a : ℤ) :=
  (B i).filter fun x => f q B x = 0 ∧ (#(miss B x) : ℤ) ≤ a

@[simp] lemma mem_good {a : ℤ} {i x : X} :
    x ∈ good q B i a ↔ x ∈ B i ∧ f q B x = 0 ∧ (#(miss B x) : ℤ) ≤ a := mem_filter

lemma sym_J (hs : dual B = B) (q : ℤ) (i : X) :
    J q B i = (#(B i ∩ thin q B) : ℤ) := by simp [J,hs]
lemma J_nn (q : ℤ) (B : Board X X) (i : X) : 0 ≤ J q B i := Int.natCast_nonneg _
lemma sym_r (hs : dual B = B) (i p : X) :
    r B i p = (#(miss B i ∩ B p) : ℤ) := by simp [r,hs]
lemma sym_fullR (hs : dual B = B) (q : ℤ) (i p : X) :
    fullR q B i p = (#(fullMiss q B i ∩ B p) : ℤ) := by simp [fullR,hs]

lemma split_row (q : ℤ) (B : Board X X) (s : Finset X) :
    (#s : ℤ) ≤ (#(s.filter fun i => f q B i = 0) : ℤ) + #(s ∩ thin q B) + #(high q B) := by
  let t := s.filter fun i => f q B i = 0
  have he : s ⊆ (t ∪ (s ∩ thin q B)) ∪ high q B := by
    intro i hi
    simp only [mem_union,t,mem_filter,mem_inter,hi,true_and,mem_thin,mem_high]
    omega
  have := card_le_card he
  have := card_union_le (t ∪ (s ∩ thin q B)) (high q B)
  have := card_union_le t (s ∩ thin q B)
  change (#s : ℤ) ≤ (#t : ℤ) + _ + _
  omega

lemma int_sub_card (u v : Finset X) :
    (#(u \ v) : ℤ) + #(u ∩ v) = (#u : ℤ) := by
  exact_mod_cast card_sdiff_add_card_inter u v

lemma r_zero {B : Board X Y} {i : X} {p : Y} (hp : p ∈ B i) : r B i p = 0 := by
  have ht : miss B i ∩ dual B p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact not_missed hp (mem_dual.mp (mem_inter.mp hj).2) (mem_inter.mp hj).1
  simp [r,ht]

lemma fullR_blank {i p : X} (hp : 0 < fullR q B i p) : p ∉ B i := by
  intro hh
  have := fullR_le q B i p
  rw [r_zero hh] at this
  omega

lemma fullR_big_set {i p : X} (hs : dual B = B) :
    fullR q B i p ≤ (#(B p) : ℤ) := by
  rw [sym_fullR hs]
  exact Int.ofNat_le.mpr (card_le_card inter_subset_right)

lemma sym_paths (hs : dual B = B) (i p : X) : paths B i p = paths B p i := by
  simpa only [hs] using paths_dual B p i

lemma sees_two (q : ℤ) {i x y : X} (hx : x ∈ B i) (hy : y ∈ B i)
    (hn : x ≠ y) : posW q B x + posW q B y ≤ cp q B i := by
  have hu : ({x,y} : Finset X) ⊆ B i := insert_subset hx (singleton_subset_iff.mpr hy)
  have he := weight_mono (pos_nn q B) hu
  simpa [cp,load,hn] using he

lemma J_seen (hs : dual B = B) (q : ℤ) {i v : X} (hv : v ∈ B i) :
    J q B i ≤ cp q B i - posW q B v + 1 := by
  have ha := isum_lo (w := posW q B) (s := (B i ∩ thin q B).erase v) (a := 1) (by
    intro x hx
    have := mem_thin.mp (mem_inter.mp (mem_erase.mp hx).2).2
    unfold posW
    omega)
  have hm := weight_mono (pos_nn q B)
    (show (B i ∩ thin q B).erase v ⊆ (B i).erase v from fun x hx =>
      mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_inter.mp (mem_erase.mp hx).2).1⟩)
  have hu := sum_erase_add (B i) (posW q B) hv
  have hb : #(B i ∩ thin q B) ≤ #((B i ∩ thin q B).erase v) + 1 := by
    by_cases h : v ∈ B i ∩ thin q B
    · exact (card_erase_add_one h).symm.le
    · simp [h]
  rw [sym_J hs]
  unfold cp load
  omega

namespace Bounds
variable (e : Bounds q h B)
include e
lemma meet_bound {i j y : X} (hij : i ≠ j) (hi : y ∈ B i) (hj : y ∈ B j) :
    (#(miss B i ∩ miss B j) : ℤ) ≤
      1+f q B i*f q B j+cp q B i+cp q B j-f q B y := by
  have ht := meeting e.free q h e.size hij hi hj
  rw [e.sym] at ht
  have hn := sum_nonneg (s := B j) (fun x _ => r_nonneg B x i)
  have := c_upper e.sym q i
  have := c_upper e.sym q j
  have := e.top
  omega

lemma rev {i p : X} (hn : p ∉ B i) :
    (#(B p) : ℤ) - r B i p = (#(B i) : ℤ) - r B p i := by
  simpa only [e.sym] using two_ways e.free hn

lemma cancel {i p x y : X} (hn : p ∉ B i) (hi : x ∈ B i) (hx : x ∈ B y) (hp : p ∈ B y) :
    r B i p ≤ 1+f q B x*f q B p+cp q B x +
      min (cp q B p) ((posW q B x+1)*J q B p) := by
  have ht := cancellation e.free q h e.size hn hi hx hp
  rw [e.sym] at ht
  have hs : ∑ t ∈ (B p).erase y, min (f q B t) (f q B x + 1) ≤ cp q B p :=
    (sum_le_sum (fun t _ => (min_le_left _ _).trans (le_max_left (f q B t) 0))).trans
      (weight_mono (pos_nn q B) (erase_subset _ _))
  have hw (t : X) (_ : t ∈ (B p).erase y) :
      min (f q B t) (f q B x+1) ≤
        (posW q B x+1) * (if t ∈ thin q B then (1:ℤ) else 0) := by
    simp only [mem_thin,posW]
    split <;> omega
  have he := sum_le_sum hw
  rw [← mul_sum, ← card_inter_sum] at he
  have hb := Int.ofNat_le.mpr (card_le_card (inter_subset_inter
    (Subset.refl (thin q B)) (erase_subset y (B p))))
  rw [inter_comm _ (B p), ← sym_J e.sym] at hb
  have hd := mul_le_mul_of_nonneg_left hb (show 0 ≤ posW q B x+1 by have := pos_nn q B x; omega)
  have := e.top
  have := c_upper e.sym q x
  omega

lemma good_size (i : X) (a : ℤ) :
    ∃ m : ℤ, 0 ≤ m ∧ m * (a - posW q B i) ≤ plusMass q B ∧
      (#(B i) : ℤ) ≤ (#(good q B i a) : ℤ) + J q B i + 100 + m := by
  let s := (B i).filter fun x => f q B x = 0
  let t := s \ good q B i a
  have ht : t ⊆ B i := sdiff_subset.trans (filter_subset _ _)
  refine ⟨#t, Int.natCast_nonneg _, ?_, ?_⟩
  · refine (isum_lo ?_).trans (mass_sub e.free e.sym q i ht)
    intro x hx
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hi,hf⟩ := mem_filter.mp hh
    have hl : a < (#(miss B x) : ℤ) := by
      by_contra! hl
      exact hn (mem_good.mpr ⟨hi,hf,hl⟩)
    have he := e.miss_hi x
    rw [hf,mul_zero] at he
    omega
  · have hh := split_row q B (B i)
    rw [← sym_J e.sym] at hh
    have := e.high_bd
    have := cut_bound s (good q B i a)
    change (#(B i) : ℤ) ≤ (#s : ℤ) + _ + _ at hh
    unfold t
    omega

lemma good_force {i x p : X} {a : ℤ} (hx : x ∈ good q B i a)
    (hp : a < fullR q B i p) : p ∈ miss B x := by
  obtain ⟨hi,hf,hh⟩ := mem_good.mp hx
  have hforce := forcing e.free q (p := p) hi (by rwa [e.sym])
  rw [e.sym] at hforce
  exact hforce (hh.trans_lt hp)

lemma lift_force {i p : X} {a : ℤ} (hp : a < fullR q B i p) :
    (#(good q B i a) : ℤ) ≤ fullR q B p i := by
  rw [sym_fullR e.sym]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hi,hf,_⟩ := mem_good.mp hx
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨miss_comm.mp (e.good_force hx hp),hf⟩,hi⟩

lemma full_lo (i : X) :
    q*f q B i - 4*q ≤ (#(fullMiss q B i) : ℤ) := by
  have he := split_row q B (miss B i)
  have := card_le_card (inter_subset_right (s₁ := miss B i) (s₂ := thin q B))
  have := e.high_bd
  have := e.thin_bd
  have := e.miss_lo i
  have := e.large
  have := cp_nn q B i
  unfold fullMiss
  omega
end Bounds


end
end HMY
