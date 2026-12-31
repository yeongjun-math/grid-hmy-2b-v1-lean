module

public import HMY.CandTransmit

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
variable {e : ℤ}
set_option exponentiation.threshold 10000

def Covered (D : Wt X) (b : ℤ) := ∃ S : Finset X,
  (#S:ℤ) ≤ b ∧ ∀ i ∉ S, ∀ j ∉ S, D i j = 0
def linked (A : Board X X) (D : Wt X) (L : Finset X) :=
  L.filter fun x => ∃ y ∈ L, y ∈ A x ∧ 0 < D x y
def far (A : Board X X) (D : Wt X) (L : Finset X) :=
  L.filter fun x => ∃ y ∈ L, y ∉ A x ∧ 0 < D x y

lemma Slim.cover_count (h : Slim D L) (hd : Side A D) (ht : T ⊆ L)
    (he : ∀ i ∈ T, i ∉ S → ∃ j ∈ L, j ∈ S ∧ 0 < D i j) :
    (#T:ℤ) ≤ 2*(#S:ℤ) := by
  have hh (i : X) (hi : i ∈ T \ S) : 1 ≤ ∑ j ∈ S ∩ L, D j i := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨j,hj,hs,he⟩ := he i ha hb
    rw [hd.symD] at he
    exact le_trans (show 1 ≤ D j i from he)
      (single_le_sum (f:=fun j => D j i) (fun j _ => hd.nnD j i) (mem_inter.mpr ⟨hs,hj⟩))
  have hu := isum_lo hh
  rw [sum_comm,mul_one] at hu
  have hv := isum_hi (s:=S ∩ L) fun j hj =>
    (weight_mono (hd.nnD j) (show T \ S ⊆ L from sdiff_subset.trans ht)).trans
      (h j (mem_inter.mp hj).2)
  rw [mul_one] at hv
  have := card_le_card (show S ∩ L ⊆ S from inter_subset_left)
  have := cut_bound T S
  omega

namespace Candidate
variable (p : Candidate q A)
include p

lemma adjacent_pair (hd : Side A D) (h : Slim D L)
    (hi : i ∈ L) (hj : j ∈ L) (hx : x ∈ linked A D L) (hy : y ∈ L)
    (he : 0 < D i j) (hf : 0 < D x y) (hij : j ∈ A i) (hix : x ∈ A i)
    (hjy : y ∈ A j) (hn : x ≠ j) : 0 < R A j x := by
  obtain ⟨hx',u,hu,ha,hb⟩ := mem_filter.mp hx
  have heu := h.unique hd.nnD hx' hu hy hb hf
  subst u
  have diy : i ≠ y := by
    intro e
    subst y
    rw [hd.symD] at hf
    exact hn (h.unique hd.nnD hi hx' hj hf he)
  have hs : ({i,y}:Finset X) ⊆ A j ∩ A x := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_inter.mpr ⟨p.swap hij,p.swap hix⟩
    exact mem_inter.mpr ⟨hjy,ha⟩
  exact pos_R.mpr ⟨Ne.symm hn,by simpa [diy] using card_le_card hs⟩

lemma few_adjacent (hd : Side A D) (h : Slim D (univ \ S)) {w : ℤ} (hw : 1 ≤ w)
    (hs : 10^10*w^2*(#S:ℤ) ≤ q^2) (hq : 10^12*w^3 ≤ q) :
    w*(#(linked A D (univ \ S)):ℤ) ≤ q^2 := by
  by_contra! ht
  have hw' : 0 < w := by omega
  have hq' : 100*w ≤ q := by
    linarith only [hq,show w ≤ w^3 by simpa using pow_le_pow_right₀ hw (show (1:ℕ) ≤ 3 by decide),hw]
  let L := univ \ S
  obtain ⟨B,hB,hb⟩ := p.avoid_cover hd hw hs hq' ht.le
  have hl : (#(linked A D L):ℤ) ≤ 2*(#B:ℤ) := by
    apply h.cover_count hd (fun _ hi => (mem_filter.mp hi).1)
    intro i hi hib
    obtain ⟨hi',j,hj,hij,he⟩ := mem_filter.mp hi
    refine ⟨j,hj,?_,he⟩
    by_contra hjb
    obtain ⟨x,hx,ha,y,hy,hys,hf,hn,hr⟩ := hb i hib j hjb he
    have hm := p.adjacent_pair hd h hi' hj hx (mem_sdiff.mpr ⟨mem_univ _,hys⟩)
      he hf hij ha hy hn
    omega
  unfold L at hl
  linarith only [ht,mul_le_mul_of_nonneg_left hl hw'.le,
    mul_le_mul_of_nonneg_left hB hw'.le,mul_le_mul_of_nonneg_right hq p.pos.le,sq_nonneg q]

/-- Outside the vertex-cover alternative, almost all vertices in the large
part have an internal, nonadjacent partner. -/
lemma dichotomy (hd : Side A D) (h : Slim D (univ \ S)) {w : ℤ} (hw : 1 ≤ w)
    (hs : 10^10*w^2*(#S:ℤ) ≤ q^2) (hq : 10^12*w^3 ≤ q) :
    Covered D ((#S:ℤ)+10^11*w^2*q) ∨
      w*(#((univ \ S) \ far A D (univ \ S)):ℤ) ≤ 2*q^2 := by
  have hw' : 0 < w := by omega
  have hq' : 100*w ≤ q := by
    linarith only [hq,show w ≤ w^3 by simpa using pow_le_pow_right₀ hw (show (1:ℕ) ≤ 3 by decide),hw]
  let L := univ \ S
  let I := L.filter fun x => ∀ y ∈ L, D x y = 0
  by_cases ht : q^2 ≤ w*(#I:ℤ)
  · left
    obtain ⟨B,hB,hb⟩ := p.avoid_cover hd hw hs hq' ht
    refine ⟨S ∪ B,?_,?_⟩
    · have := card_union_le S B; omega
    intro i hi j hj
    have := hd.nnD i j
    by_contra hn
    obtain ⟨x,hx,_,y,_,hys,hf,_⟩ := hb i (fun h => hi (mem_union_right _ h))
      j (fun h => hj (mem_union_right _ h)) (by omega)
    exact hf.ne' ((mem_filter.mp hx).2 y (mem_sdiff.mpr ⟨mem_univ _,hys⟩))
  right
  have hc : (#(L \ far A D L):ℤ) ≤ (#I:ℤ) + #(linked A D L) := by
    apply cover_card
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    by_cases hi : x ∈ I
    · exact Or.inl hi
    have : ¬∀ y ∈ L, D x y = 0 := fun e => hi (mem_filter.mpr ⟨h₁,e⟩)
    push Not at this
    obtain ⟨y,hy,he⟩ := this
    have hl := hd.nnD x y
    have hu : 0 < D x y := by omega
    have ha : y ∈ A x := by
      by_contra hn
      exact h₂ (mem_filter.mpr ⟨h₁,y,hy,hn,hu⟩)
    exact Or.inr (mem_filter.mpr ⟨h₁,y,hy,ha,hu⟩)
  have ht' := mul_le_mul_of_nonneg_left hc hw'.le
  unfold L at ht'
  linarith only [ht,ht',p.few_adjacent hd h hw hs hq]

end Candidate

end Full

end
end HMY
