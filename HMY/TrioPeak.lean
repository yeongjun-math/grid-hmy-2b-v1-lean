module

public import HMY.TrioMax

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


namespace Twin
variable {C : Board X X} {s i j k l m u v w x y z a b d e : X}
variable {F H D E : Wt X}
namespace Trio
variable (p : Trio q C F H)
include p


variable {S T : Finset X}

lemma closed_peak (hf : ∀ i ∈ S, ∀ j, 0 < F i j → j ∈ S)
    (h₂ : ∀ i ∈ S, same F H i = 2)
    (hx : ∀ x, #(S ∩ C x) ≤ #(S ∩ C i))
    (hs : #((univ : Finset X).filter fun x => #(S ∩ C x) = #(S ∩ C i)) ≤ 3) :
    same F H i = 2 := by
  have hg (a : X) (ha : a ∈ S) (b : X) (hb : 0 < H a b) : b ∈ S :=
    hf a ha b (by rw [(p.match_iff _).mp (h₂ a ha) b];exact hb)
  apply p.tiny hs _ _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  · intro a ha b hb
    have he := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,(p.maximum_closed p.blue hf
      (fun x => (hx x).trans he.ge) hb).trans he⟩
  · intro a ha b hb
    have he := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,(p.maximum_closed p.red hg
      (fun x => (hx x).trans he.ge) hb).trans he⟩

lemma hotspots : ∃ S : Finset X, S.Nonempty ∧ S ⊆ loops C ∧
    (∀ i ∈ S, F i i ≠ 2) ∧ (∀ i ∈ S, same F H i = 2) ∧
    ∀ i ∈ S, ∀ j, 0 < F i j → j ∈ S := by
  obtain ⟨B,hb,h₂,hf,hno⟩ := p.dense
  have hq := p.large
  have hpos : 0 < #B := by omega
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun x => #(B ∩ C x))
    ((card_pos.mp hpos).mono (subset_univ _))
  have hh (x : X) : #(B ∩ C x) ≤ #(B ∩ C i) := mx x (mem_univ _)
  have ha : 9 < #(B ∩ C i) := by
    by_contra! ht
    have hs : B ⊆ (loops C).biUnion (fun x => B ∩ C x) := by
      intro j hj
      obtain ⟨x,hx,he⟩ := p.saw (h₂ j hj)
      exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hj,p.symm he⟩⟩
    have h₁ := card_le_card hs
    have h' := union_bound (U:=fun x => B ∩ C x) (S:=loops C) (m:=9)
      (fun x _ => Int.ofNat_le.mpr ((hh x).trans ht))
    have := p.fewLoops
    omega
  let S := univ.filter fun x => #(B ∩ C x) = #(B ∩ C i)
  have hs (x : X) : x ∈ S ↔ #(B ∩ C x) = #(B ∩ C i) := by simp [S]
  have hl : S ⊆ loops C := by
    intro x hx
    rw [hs] at hx
    apply mem_loops.mpr
    by_contra hn
    have := p.hits hn B h₂
    omega
  refine ⟨S,⟨i,(hs i).mpr rfl⟩,hl,?_,?_,?_⟩
  · intro x hx he
    have h := disjoint_iff_inter_eq_empty.mp (hno x he).symm
    rw [hs,h,card_empty] at hx
    omega
  · intro x hx
    have htx := (hs x).mp hx
    apply p.closed_peak hf h₂ (fun t => (hh t).trans htx.ge)
    rw [htx]
    exact (card_le_card hl).trans p.fewLoops
  · intro x hx y hy
    have htx := (hs x).mp hx
    exact (hs y).mpr ((p.maximum_closed p.blue hf
      (fun t => (hh t).trans htx.ge) hy).trans htx)


lemma pair_forced (h : ∀ a ∈ S, same F H a = 2)
    (hi : 2 ≤ #(S ∩ C i)) (hj : S ∩ C i ⊆ S ∩ C j) : i = j := by
  have hn : ¬ #(S ∩ C i) ≤ 1 := by omega
  rw [card_le_one] at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  obtain ⟨aa,ai⟩ := mem_inter.mp ha
  obtain ⟨_,bi⟩ := mem_inter.mp hb
  have aj := (mem_inter.mp (hj ha)).2
  have bj := (mem_inter.mp (hj hb)).2
  obtain ⟨x,_,_,hx⟩ := p.witness hab ((p.match_iff _).mp (h a aa) b)
  exact (hx _ (p.symm ai) (p.symm bi)).trans (hx _ (p.symm aj) (p.symm bj)).symm

lemma few_pairs (h : ∀ a ∈ S, same F H a = 2) (hs : #S = 3) (ht : ∀ x ∈ T, #(S ∩ C x) = 2) :
    #T ≤ 3 := by
  have ha (x : X) (hx : x ∈ T) : ∃ y : X, S \ (S ∩ C x) = {y} :=
    card_eq_one.mp (by rw [card_sdiff_of_subset inter_subset_left,hs,ht x hx])
  by_cases hn : T.Nonempty
  · obtain ⟨u,h₀⟩ := hn
    let : Nonempty X := ⟨u⟩
    choose! f hf using ha
    rw [← hs]
    apply card_le_card_of_injOn f
    · intro x hx
      have hh : f x ∈ S \ (S ∩ C x) := by rw [hf x hx];simp
      exact (mem_sdiff.mp hh).1
    · intro x hx y hy he
      apply p.pair_forced h (ht x hx).ge
      intro z hz
      by_contra h'
      have hm : z ∈ S \ (S ∩ C y) := mem_sdiff.mpr ⟨(mem_inter.mp hz).1,h'⟩
      rw [hf y hy,← he,← hf x hx] at hm
      exact (mem_sdiff.mp hm).2 hz
  rw [not_nonempty_iff_eq_empty.mp hn];simp

theorem impossible : False := by
  obtain ⟨S,⟨a,ha⟩,hl,hfix,h₂,hf⟩ := p.hotspots
  have hs : #S ≤ 3 := (card_le_card hl).trans p.fewLoops
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ S, a ≠ b := by
    by_contra! he
    obtain ⟨x,y,r⟩ := p.blue.splitRow a
    have hx := he x (hf a ha x r.pos)
    have hy := he y (hf a ha y r.flip.pos)
    subst x y
    exact hfix a ha r.two
  obtain ⟨w,hwa,hwb,_⟩ := p.witness hne ((p.match_iff _).mp (h₂ a ha) b)
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun x => #(S ∩ C x)) ⟨w,mem_univ _⟩
  have hm (x : X) : #(S ∩ C x) ≤ #(S ∩ C i) := mx x (mem_univ _)
  have hi : 2 ≤ #(S ∩ C i) := by
    refine le_trans ?_ (hm w)
    by_contra! h
    exact hne (card_le_one.mp (show #(S ∩ C w) ≤ 1 by omega)
      a (mem_inter.mpr ⟨ha,p.symm hwa⟩) b (mem_inter.mpr ⟨hb,p.symm hwb⟩))
  have he : #(S ∩ C i) < #S := by
    by_contra! h
    have hy : S ∩ C i = S := eq_of_subset_of_card_le inter_subset_left h
    have hiS : S ⊆ C i := inter_eq_left.mp hy
    have hforce (x : X) (hx : x ∈ S) : 2 ≤ ∑ t ∈ C i, F x t := by
      have heq := layer_sum p.blue hf x
      rw [ite_eq_left hx] at heq
      exact heq.ge.trans (weight_mono (p.blue.nn x) hiS)
    obtain ⟨z,_,_,hz⟩ := p.witness hne ((p.match_iff _).mp (h₂ a ha) b)
    have hei := hz _ (p.symm (hiS ha)) (p.symm (hiS hb))
    subst z
    have hv := p.fixed_loop (p.blue.force hz (hforce a ha) (hforce b hb))
    have ea := p.independent (h₂ a ha) (mem_loops.mp (hl ha)) hv (p.symm (hiS ha))
    have eb := p.independent (h₂ b hb) (mem_loops.mp (hl hb)) hv (p.symm (hiS hb))
    exact hne (ea.trans eb.symm)
  have hh : #(S ∩ C i) = 2 := by omega
  have hS : S = loops C := eq_of_subset_of_card_le hl (by have := p.fewLoops;omega)
  have hti := p.closed_peak hf h₂ hm (p.few_pairs h₂ (by omega) (by
    intro x hx
    exact (mem_filter.mp hx).2.trans hh))
  obtain ⟨m,hm⟩ := p.saw_odd hti
  rw [← hS,hh] at hm
  omega

end Trio
end Twin

end
end HMY
