module

public import HMY.Obstructions

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma three_in {a b c s : Finset X} (ha : a ⊆ s) (hb : b ⊆ s) (hc : c ⊆ s) :
    (#a : ℤ)+#b+#c ≤ (#s : ℤ)+#(a ∩ b)+#(b ∩ c)+#(a ∩ c) := by
  have ht := two_in (union_subset ha hb) hc
  have hu := card_union_add_card_inter a b
  have hh : (#((a ∪ b) ∩ c) : ℤ) ≤ (#(a ∩ c) : ℤ) + #(b ∩ c) := by
    apply cover_card
    intro x hx
    obtain ⟨h,hc⟩ := mem_inter.mp hx
    exact (mem_union.mp h).imp (fun he => mem_inter.mpr ⟨he,hc⟩)
      (fun he => mem_inter.mpr ⟨he,hc⟩)
  omega

lemma four_in {a b c d s : Finset X} (ha : a ⊆ s) (hb : b ⊆ s)
    (hc : c ⊆ s) (hd : d ⊆ s) :
    (#a : ℤ)+#b+#c+#d ≤ (#s : ℤ)+#(a ∩ b)+#(a ∩ c)+#(a ∩ d)+#(b ∩ c)+#(b ∩ d)+#(c ∩ d) := by
  have ht := three_in (union_subset ha hb) hc hd
  have hu := card_union_add_card_inter a b
  have hh (x : Finset X) : (#((a ∪ b) ∩ x) : ℤ) ≤ (#(a ∩ x) : ℤ) + #(b ∩ x) := by
    apply cover_card
    intro y hy
    obtain ⟨h,hx⟩ := mem_inter.mp hy
    exact (mem_union.mp h).imp (fun he => mem_inter.mpr ⟨he,hx⟩)
      (fun he => mem_inter.mpr ⟨he,hx⟩)
  have := hh c
  have := hh d
  omega

lemma four_card {s : Finset X} (hs : 4 ≤ #s) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, ∃ l ∈ s,
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #s)
  have := card_erase_add_one hi
  obtain ⟨j,hj,k,hk,l,hl,hjk,hjl,hkl⟩ := triple_card (s := s.erase i) (by omega)
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  obtain ⟨hli,hl⟩ := mem_erase.mp hl
  exact ⟨i,hi,j,hj,k,hk,l,hl,hji.symm,hki.symm,hli.symm,hjk,hjl,hkl⟩

lemma thin_pay (q : ℤ) (B : Board X X) (v : X) :
    (#(thin q B) : ℤ) + posW q B v ≤ plusMass q B + 1 := by
  let s := (thin q B).erase v
  have hu : posW q B v + ∑ x ∈ s, posW q B x ≤ plusMass q B := by
    rw [← sum_insert (show v ∉ s from notMem_erase _ _)]
    exact weight_total (pos_nn q B) _
  have hh := isum_lo (s := s) (w := posW q B) (a := 1) (by
    intro x hx
    have := mem_thin.mp (mem_erase.mp hx).2
    unfold posW
    omega)
  have hn : #(thin q B) ≤ #s+1 := by
    by_cases he : v ∈ thin q B
    · exact le_of_eq (card_erase_add_one he).symm
    · simp [s,he]
  omega

lemma exclude_two (s a b : Finset X) :
    (#(s \ (a ∩ b)) : ℤ) ≤ (#(s \ a) : ℤ) + #(s \ b) := by
  apply cover_card
  intro x hx
  simp only [mem_sdiff,mem_inter] at hx ⊢
  grind

lemma restricted_inter {s a b u v : Finset X} (ha : u ⊆ a \ s) (hb : v ⊆ b \ s) :
    (#(u ∩ v) : ℤ) + #s ≤ (#(a ∩ b) : ℤ) + #(s \ a) + #(s \ b) := by
  have ht : u ∩ v ⊆ (a ∩ b) \ s := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_inter.mp hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (ha h)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h1,(mem_sdiff.mp (hb h')).1⟩,h2⟩
  have := card_le_card ht
  have h1 := int_sub_card (a ∩ b) s
  have h2 := int_sub_card s (a ∩ b)
  rw [inter_comm s] at h2
  have := exclude_two s a b
  omega

lemma union_cap {s : Finset X} {U : X → Finset X} {b d : ℤ}
    (hb : ∀ x ∈ s, d*(#(U x) : ℤ) ≤ b) (hd : 0 ≤ d) :
    d*(#(s.biUnion U) : ℤ) ≤ (#s : ℤ)*b := by
  have ht : (#(s.biUnion U) : ℤ) ≤ ∑ i ∈ s, (#(U i) : ℤ) := by
    exact_mod_cast (card_biUnion_le (s := s) (t := U))
  have he := isum_hi hb
  rw [← mul_sum] at he
  exact (mul_le_mul_of_nonneg_left ht hd).trans he

def clean (q : ℤ) (B : Board X X) (v : X) :=
  ((usable q B v \ remote q B v) \ triangular q B v) \ special q B
def key (q : ℤ) (B : Board X X) (i : X) :=
  potential q B i ∩ special q B
def own (q : ℤ) (B : Board X X) (i : X) :=
  if i ∈ potential q B i then B i else ∅
def remSet (q : ℤ) (B : Board X X) (T : Finset X) (i : X) :=
  (miss B i \ T) \ own q B i
def remThin (q : ℤ) (B : Board X X) (T : Finset X) (i : X) :=
  remSet q B T i ∩ thin q B

structure Survivor (q : ℤ) (B : Board X X) (v : X) (U : Finset X) (i : X) : Prop where
  typ : Typical q B v i
  tag : key q B i = U
  diag : i ∈ potential q B i → 2 ≤ f q B i
  all : ∀ p ∈ potential q B i, p ∈ U ∨ p = i

lemma survive (e : Bounds q h B) (w : Large q) {i v : X} (hi : i ∈ clean q B v)
    {U : Finset X} (hu : key q B i = U) : Survivor q B v U i := by
  obtain ⟨h1,hs⟩ := mem_sdiff.mp hi
  obtain ⟨h2,ht⟩ := mem_sdiff.mp h1
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h2
  have t := as_typical e.sym (mem_filter.mp ha).1
  refine ⟨t,hu,?_,?_⟩
  · intro hp
    have hn : B i ⊆ miss B i := by
      by_contra hh
      exact ht (mem_filter.mpr ⟨ha,hp,hs,hh⟩)
    have := t.low
    have := t.short e w
    have := t.few e.sym
    have := w.base
    by_contra! hf
    exact t.dark (mem_light.mpr ⟨by omega,hn,by omega,by omega⟩)
  · intro p hp
    by_cases hx : p ∈ special q B
    · left; rw [← hu]; exact mem_inter.mpr ⟨hp,hx⟩
    · right
      by_contra hh
      exact hb (mem_filter.mpr ⟨ha,p,hp,hx,hh⟩)

namespace Survivor
variable {v i j : X} {U : Finset X}
lemma own_card (t : Survivor q B v U i) (w : Large q) :
    (#(own q B i) : ℤ) + q ≤ q*f q B i := by
  have hq := w.base
  unfold own
  split
  next hp =>
    have hh := t.diag hp
    have he := deg_f q B i
    nlinarith
  next =>
    rw [card_empty, Nat.cast_zero, zero_add]
    nlinarith [t.typ.low]

lemma outer (t : Survivor q B v U i) (e : Bounds q h B) (w : Large q) :
    (#(U.biUnion B \ miss B i) : ℤ) ≤ 10^53 := by
  have ht : U ⊆ special q B := by rw [← t.tag]; exact inter_subset_right
  have hl := (card_le_card ht).trans (special_bd e w)
  have hu (p : X) (hp : p ∈ U) :
      1 * (#(B p \ miss B i) : ℤ) ≤ 10^27 := by
    rw [← t.tag] at hp
    simpa only [one_mul] using (t.typ.force e w (mem_inter.mp hp).1).2.2
  have he := union_cap (U := fun p => B p \ miss B i) hu (by decide)
  have hs : U.biUnion B \ miss B i ⊆ U.biUnion (fun p => B p \ miss B i) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨h,hn⟩⟩
  have := card_le_card hs
  omega

lemma few_full (t : Survivor q B v U i) (e : Bounds q h B) (w : Large q) :
    100*(#((remSet q B (U.biUnion B) i).filter (fun x => f q B x = 0)) : ℤ) ≤ q := by
  let R := (remSet q B (U.biUnion B) i).filter (fun x => f q B x = 0)
  have hsub : R ⊆ fullMiss q B i := by
    intro x hx
    obtain ⟨h,hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,hf⟩
  obtain ⟨x,hx,hf,hd⟩ := t.typ.witness e w
  have hcover := cover e.free q hx (by rwa [e.sym])
  rw [e.sym] at hcover
  have hr : R ⊆ (miss B x).biUnion (fun p => R ∩ B p) := by
    intro y hy
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp (hcover (hsub hy))
    exact mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨hy,he⟩⟩
  have hq := w.base
  have hh (p : X) (_ : p ∈ miss B x) : 10^24*(#(R ∩ B p) : ℤ) ≤ q := by
    by_cases hp : p ∈ potential q B i
    · have hz : R ∩ B p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,hpy⟩ := mem_inter.mp hy
        obtain ⟨h1,h2⟩ := mem_sdiff.mp (mem_filter.mp hy).1
        rcases t.all p hp with hu|he
        · exact (mem_sdiff.mp h1).2 (mem_biUnion.mpr ⟨p,hu,hpy⟩)
        · subst p; exact h2 (by simpa [own,hp] using hpy)
      rw [hz,card_empty]
      omega
    rw [mem_potential,sym_fullR e.sym] at hp
    have := card_le_card (inter_subset_inter hsub (Subset.refl (B p)))
    omega
  have hcap := union_cap (U := fun p => R ∩ B p) hh (by decide)
  have := card_le_card hr
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ q by omega)
  change 100*(#R : ℤ) ≤ q
  linarith

lemma rem_lower (t : Survivor q B v U i) (e : Bounds q h B) (w : Large q) :
    99*q + 100*(posW q B v - #(U.biUnion B)) - 10^5 ≤
      100*(#(remThin q B (U.biUnion B) i) : ℤ) := by
  have := e.miss_lo i
  have := seen_le_cp e.sym q ((sym_mem e.sym).mp t.typ.inc)
  have := t.own_card w
  have := cut_bound (miss B i) (U.biUnion B)
  have := cut_bound (miss B i \ U.biUnion B) (own q B i)
  have he := split_row q B (remSet q B (U.biUnion B) i)
  have hf := t.few_full e w
  have := e.high_bd
  unfold remThin remSet at *
  omega

lemma rem_meet (t : Survivor q B v U i) (u : Survivor q B v U j) (e : Bounds q h B)
    (w : Large q) (hne : i ≠ j) :
    (#(remThin q B (U.biUnion B) i ∩ remThin q B (U.biUnion B) j) : ℤ)
      ≤ posW q B v - #(U.biUnion B) + 10^54 := by
  have he := restricted_inter (s := U.biUnion B)
    (show remThin q B (U.biUnion B) i ⊆ miss B i \ U.biUnion B from
      inter_subset_left.trans sdiff_subset)
    (show remThin q B (U.biUnion B) j ⊆ miss B j \ U.biUnion B from
      inter_subset_left.trans sdiff_subset)
  have := t.outer e w
  have := u.outer e w
  have := t.typ.meet u.typ e hne
  omega

lemma no_four {k l : X} (a : Survivor q B v U i) (b : Survivor q B v U j)
    (c : Survivor q B v U k) (d : Survivor q B v U l) (e : Bounds q h B) (w : Large q)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : False := by
  have ha (x : X) : remThin q B (U.biUnion B) x ⊆ thin q B := inter_subset_right
  have := four_in (ha i) (ha j) (ha k) (ha l)
  have := a.rem_lower e w
  have := b.rem_lower e w
  have := c.rem_lower e w
  have := a.rem_meet b e w hij
  have := a.rem_meet c e w hik
  have := b.rem_meet c e w hjk
  have := d.rem_lower e w
  have := a.rem_meet d e w hil
  have := b.rem_meet d e w hjl
  have := c.rem_meet d e w hkl
  have := thin_pay q B v
  have := e.P
  have := e.pos v
  have := w.base
  omega
end Survivor



lemma few_clean (e : Bounds q h B) (w : Large q) (v : X) :
    (#(clean q B v) : ℤ) ≤ (colors : ℤ) * 3 := by
  by_contra! hc
  have ht : (#(special q B).powerset : ℤ) * 3 < (#(clean q B v) : ℤ) := by
    have := mark_colors (special_bd e w)
    omega
  obtain ⟨U,_,he⟩ := fiber_size (key q B)
    (fun _ _ => mem_powerset.mpr inter_subset_right) ht
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hij,hik,hil,hjk,hjl,hkl⟩ := four_card
    (s := (clean q B v).filter fun i => key q B i = U) (by omega)
  have ha (x : X) (hx : x ∈ (clean q B v).filter fun i => key q B i = U) :
      Survivor q B v U x := survive e w (mem_filter.mp hx).1 (mem_filter.mp hx).2
  exact Survivor.no_four (ha i hi) (ha j hj) (ha k hk) (ha l hl) e w hij hik hil hjk hjl hkl

theorem few_dark (e : Bounds q h G) (w : Large q) (g : Simple G) (ex : Exchange G) (v : X) :
    10^18*(#(G v ∩ (thin q G \ light q G)) : ℤ) ≤ q := by
  have hc := few_clean e w v
  unfold clean at hc
  have := cut_bound ((usable q G v \ remote q G v) \ triangular q G v) (special q G)
  have := cut_bound (usable q G v \ remote q G v) (triangular q G v)
  have := cut_bound (usable q G v) (remote q G v)
  have := typical_loss e v
  have := usable_loss e w v
  have := special_bd e w
  have := triangular_bd e w g v
  have := remote_bd e w g ex v
  have := w.color_bound
  have := w.match_bound
  have := w.base
  omega


end
end HMY
