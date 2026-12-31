module

public import HMY.Roots

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

def spills (q : ℤ) (B : Board X X) (I : Finset X) (i x : X) : Finset X :=
  (I.erase i).biUnion fun j => gaps q B x ∩ gaps q B j

namespace Roots
variable {I : Finset X} {i x : X} (d : Roots q B I) (a : Tight q h G B)
include d a

lemma rank : #I ≤ 3 := by
  by_contra! he
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (s := I) (n := 4) (by omega)
  have hl := overlap_in (gaps q B) T (thin q B) (a := q-10^16) (b := 28) (by decide)
    (fun _ hx => a.gap_pos (d.sub (ht hx))) (fun _ _ => inter_subset_right)
    (fun i hi j hj hn => by
      have := a.short_common hn (d.meets i (ht hi) j (ht hj) hn)
      omega)
  rw [hc] at hl
  have := a.e.thin_bd
  have := a.w.base
  omega

lemma spills_bd (hx : x ∈ rootPart q B I i) : (#(spills q B I i x) : ℤ) ≤ 84 := by
  have h (j : X) (hj : j ∈ I.erase i) : 1*(#(gaps q B x ∩ gaps q B j) : ℤ) ≤ 28 := by
    obtain ⟨hn,he⟩ := (part_iff.mp hx).2 j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    have := a.short_common hn he
    omega
  have := union_cap (U := fun j => gaps q B x ∩ gaps q B j) h (by decide)
  have := (card_le_card (erase_subset i I)).trans (d.rank a)
  unfold spills
  omega

omit d a in
lemma spills_cover (hx : x ∈ rootPart q B I i) {y : X} (hy : y ∈ gaps q B x) :
    y ∈ rootPart q B I i ∨ y ∈ spills q B I i x := by
  by_cases ht : y ∈ rootPart q B I i
  · exact Or.inl ht
  right
  obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
  by_contra hn
  apply ht
  apply part_iff.mpr
  refine ⟨hy2,?_⟩
  intro j hj hji
  have hg := (part_iff.mp hx).2 j hj hji
  have hne : y ≠ j := by
    intro he
    subst j
    exact hg.2 (mem_miss.mp hy1).2
  refine ⟨hne,?_⟩
  intro hh
  exact hn (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hji,hj⟩,
    mem_inter.mpr ⟨hy,mem_inter.mpr ⟨mem_miss.mpr ⟨hne,by rw [inter_comm]; exact hh⟩,hy2⟩⟩⟩)

lemma gap_cost (hx : x ∈ rootPart q B I i) :
    q*f q B x ≤ (#(rootPart q B I i) : ℤ) + 10^17 := by
  have ht := cover_card (s := gaps q B x) (fun _ hy => spills_cover hx hy)
  have := d.spills_bd a hx
  have := a.gap_lo x
  omega

lemma part_low (hi : i ∈ I) : q - 10^17 ≤ (#(rootPart q B I i) : ℤ) := by
  have := d.gap_cost a (d.own hi)
  have := mul_le_mul_of_nonneg_left (mem_thin.mp (d.sub hi)) (by have := a.w.base; omega : 0 ≤ q)
  omega

lemma part_one (hi : i ∈ I) (hx : x ∈ rootPart q B I i) : f q B x = 1 := by
  have hs := (d.pack hi).sum
  have hl := isum_lo (w := fun j => (#(B j):ℤ)) (s := rootPart q B I i) (a := q-2)
    (by intro j _; have := a.three_def j; have := deg_f q B j; omega)
  have hq := a.w.base
  have ht : (#(rootPart q B I i):ℤ) ≤ q+4 := by
    have := a.e.top
    have := a.e.size
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh.le (show 0 ≤ q-2 by omega)
    linarith
  have := mem_thin.mp (part_iff.mp hx).1
  by_contra hn
  have := mul_le_mul_of_nonneg_left (show 2 ≤ f q B x by omega) (by omega : 0 ≤ q)
  have := d.gap_cost a hx
  omega

lemma part_high (hi : i ∈ I) : (#(rootPart q B I i):ℤ) ≤ q+1 := by
  have hs := (d.pack hi).sum
  have hl := isum_lo (w := fun j => (#(B j):ℤ)) (s := rootPart q B I i) (a := q)
    (by intro j hj; have := d.part_one a hi hj; have := deg_f q B j; omega)
  have hq := a.w.base
  have := a.e.top
  have := a.e.size
  by_contra! hh
  have hh' := mul_le_mul_of_nonneg_right (show q+2 ≤ (#(rootPart q B I i):ℤ) by omega)
    (show 0 ≤ q by omega)
  linarith

lemma rest_bd : (#(thin q B \ I.biUnion (rootPart q B I)) : ℤ) ≤ 252 := by
  have hs : thin q B \ I.biUnion (rootPart q B I) ⊆ I.biUnion (fun i => spills q B I i i) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    rcases d.cover hx with he|⟨i,hi,he⟩
    · exact False.elim (hn (mem_biUnion.mpr ⟨x,he,d.own he⟩))
    · rcases spills_cover (d.own hi) he with h|h
      · exact False.elim (hn (mem_biUnion.mpr ⟨i,hi,h⟩))
      · exact mem_biUnion.mpr ⟨i,hi,h⟩
  have := card_le_card hs
  have := union_cap (s := I) (U := fun i => spills q B I i i) (d := 1) (b := 84)
    (fun _ hi => by rw [one_mul]; exact d.spills_bd a (d.own hi)) (by decide)
  have := d.rank a
  omega

lemma budget : (#I:ℤ)*(q-10^17) ≤ deficit q G := by
  have hd : (↑I : Set X).PairwiseDisjoint (rootPart q B I) := by
    intro i hi j _ hn
    exact Finset.disjoint_left.mpr fun _ hx hy => hn (d.unique hi hx hy)
  have hs : I.biUnion (rootPart q B I) ⊆ thin q B := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact (part_iff.mp he).1
  have he : (#(I.biUnion (rootPart q B I)) : ℤ) = ∑ i ∈ I, (#(rootPart q B I i):ℤ) := by
    rw [card_biUnion hd,Nat.cast_sum]
  have ht := isum_lo (s := I) (fun _ hi => d.part_low a hi)
  have := card_le_card hs
  have := card_thin_le a.bd
  have := marks_mono a.l.en
  rw [deficit_eq] at *
  omega
end Roots

end
end HMY
