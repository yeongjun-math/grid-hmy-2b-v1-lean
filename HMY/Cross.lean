module

public import HMY.Peak

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def part (q : ℤ) (B : Board X X) (i : X) := good q B i (96*q/100)

structure SplitSets (q : ℤ) (G : Board X X) (i w : X) (S T : Finset X) : Prop where
  ne : i ≠ w
  left : S ⊆ G i
  right : T ⊆ G w
  extL : w ∉ S
  extR : i ∉ T
  dj : Disjoint S T
  costL : 10^17*((#(G i) : ℤ) - #S) ≤ q
  costR : 10^17*((#(G w) : ℤ) - #T) ≤ q
  cross : ∀ x ∈ S, ∀ y ∈ T, G x ∩ G y = ∅

namespace Sparse
variable (a : Sparse q h G B) {i w x y : X}
include a

lemma part_loss (i : X) : 10^17*((#(B i) : ℤ) - #(part q B i)) ≤ q := by
  have := a.w.base
  exact a.good_many i (by omega)

lemma part_sub (hi : 0 < f q B i) : part q B i ⊆ G i := by
  intro x hx
  obtain ⟨hx,hf,_⟩ := mem_good.mp hx
  exact a.l.off hx (by intro he; rw [he] at hf; omega)

lemma part_disjoint (hx : x ∈ part q B i)
    (hc : q ≤ 10^13*(#(B w ∩ pool q B i) : ℤ)) (hy : y ∈ part q B w) :
    x ∈ miss B y := by
  have hq := a.w.base
  have hsub : part q B w ∩ pool q B i ⊆ fullMiss q B x ∩ B w := by
    intro p hp
    obtain ⟨hw,hi⟩ := mem_inter.mp hp
    obtain ⟨hp,hf,_⟩ := mem_good.mp hw
    have ht := (mem_pool.mp hi).2
    have hm := a.e.good_force (i := i) (a := 96*q/100) hx (by omega : 96*q/100 < fullR q B i p)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm,hf⟩,hp⟩
  have hcut : (#(B w ∩ pool q B i) : ℤ) ≤ (#(part q B w ∩ pool q B i) : ℤ) +
      #(B w \ part q B w) := by
    apply cover_card
    intro p hp
    simp only [mem_inter,mem_sdiff] at hp ⊢
    grind
  have hcost := int_sub_card (B w) (part q B w)
  rw [inter_eq_right.mpr (show part q B w ⊆ B w from filter_subset _ _)] at hcost
  have hr : q / 10^15 < fullR q B x w := by
    rw [sym_fullR a.e.sym]
    have := a.part_loss w
    have := card_le_card hsub
    omega
  have hl := a.e.lift_force hr
  obtain ⟨m,hm,hm',ht⟩ := a.e.good_size x (q/10^15)
  have hf := (mem_good.mp hx).2.1
  rw [posW,hf,max_self,sub_zero] at hm'
  have hn : m ≤ 10^16 := by
    have hb : q ≤ 2*10^15*(q/10^15) := by omega
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    linarith only [mul_le_mul_of_nonneg_left hb hm,hm',a.e.P,hq]
  have := a.few x
  unfold f at hf
  exact a.e.good_force (a := 96*q/100) hy (by omega)

lemma split_sets (hi : 0 < f q B i) (hw : 0 < f q B w) (hn : i ≠ w)
    (hc : q ≤ 10^13*(#(B w ∩ pool q B i) : ℤ)) :
    SplitSets q G i w (part q B i) (part q B w) := by
  refine ⟨hn,a.part_sub hi,a.part_sub hw,?_,?_,?_,?_,?_,?_⟩
  · intro he
    have := (mem_good.mp he).2.1
    omega
  · intro he
    have := (mem_good.mp he).2.1
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_miss.mp (a.part_disjoint hx hc hy)).1 rfl
  · have := a.part_loss i
    have := card_le_card (a.l.en i)
    omega
  · have := a.part_loss w
    have := card_le_card (a.l.en w)
    omega
  · intro x hx y hy
    have he := (mem_miss.mp (a.part_disjoint hx hc hy)).2
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact disj_at he (a.l.en _ (mem_inter.mp hz).2) (a.l.en _ (mem_inter.mp hz).1)

theorem dichotomy :
    (∃ i w S T, SplitSets q G i w S T) ∨ (∀ i, posW q B i ≤ 10^7) := by
  by_cases ht : ∀ i, posW q B i ≤ 10^7
  · exact Or.inr ht
  push Not at ht
  obtain ⟨j,hj⟩ := ht
  obtain ⟨i,_,hi⟩ := exists_max_image univ (posW q B) (univ_nonempty_iff.mpr ⟨j⟩)
  have hh := hi j (mem_univ _)
  have hp : 10^7 ≤ posW q B i := by omega
  have he : PeakAt q (posW q B i) B i := ⟨by unfold posW at *; omega,hp,fun x => hi x (mem_univ _)⟩
  obtain ⟨w,hn,hw,hc⟩ := he.shared_point a
  have := a.w.base
  have hi' : 0 < f q B i := by unfold posW at hp; omega
  have hw' : 0 < f q B w := by unfold posW at hw; omega
  exact Or.inl ⟨i,w,_,_,a.split_sets hi' hw' hn.symm hc⟩
end Sparse


end
end HMY
