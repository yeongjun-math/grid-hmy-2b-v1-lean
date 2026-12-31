module

public import HMY.TrioWindow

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

lemma picked (hmany : q < 25*(#(single F H):ℤ)) : ∃ i, same F H i = 1 ∧
    (∀ j, 0 < F i j → j ∉ exc F H) ∧ (∀ j, 0 < H i j → j ∉ exc F H) := by
  let S := exc F H
  have hn : ¬single F H ⊆ reach F S ∪ reach H S := by
    intro ht
    have := p.few
    have := p.large
    have := (card_le_card ht).trans (card_union_le _ _)
    have := p.blue.reach_le S
    have := p.red.reach_le S
    unfold S at *
    omega
  obtain ⟨i,hi,hm⟩ := not_subset.mp hn
  refine ⟨i,(mem_filter.mp hi).2,?_,?_⟩
  · exact fun j hj he => hm (mem_union_left _ (p.blue.at_reach hj he))
  · exact fun j hj he => hm (mem_union_right _ (p.red.at_reach hj he))

lemma other_pair (h : Colors F H D E) (hd : D i j = 2) (he : E i j = 1)
    (hz : ∀ t, F t t = 0) (hn : ∀ a, 0 < E i a → a ∉ exc F H) :
    ∃ a b, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ a ≠ b ∧
      Row D a b b ∧ Row E i j a ∧ Row E j i b ∧ Row E a i b := by
  obtain ⟨d,e,m⟩ := h.facts p.blue p.red p.mix
  have dz (t : X) : D t t = 0 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz _
    · rw [← p.diag,hz]
  have ez (t : X) : E t t = 0 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [← p.diag,hz]
    · exact hz _
  obtain ⟨a,ja,ri⟩ := e.one he
  obtain ⟨b,ib,rj⟩ := e.one ((e.sym j i).trans he)
  have ij : i ≠ j := by intro ht; subst j; have := dz i; omega
  have ia : i ≠ a := by intro ht; subst a; have := ri.flip.pos; rw [ez] at this; omega
  have jb : j ≠ b := by intro ht; subst b; have := rj.flip.pos; rw [ez] at this; omega
  have rd := d.full hd
  have rd' := d.full ((d.sym j i).trans hd)
  have ht := m.exchange rd ri b
  rw [d.sym b j,rd'.zero ib.symm ib.symm,e.sym b j,rj.flip.one ib.symm,d.sym b a] at ht
  have hab : D a b = 2 := by omega
  have ab : a ≠ b := by intro hx; subst b; have := dz a; omega
  have hp : 0 < E a b := by
    by_contra! hm
    have hh := hn a ri.flip.pos
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := p.code_min a b
      omega
    · exact hh (mem_filter.mpr ⟨mem_univ _,b,by omega⟩)
  exact ⟨a,b,ij,ia,ib,ja,jb,ab,d.full hab,ri,rj,e.both (e.symp ri.flip.pos) hp ib⟩


lemma twin_forced (h : Colors F H D E) (hd : D i j = 2) (he : E i j = 1)
    (hz : ∀ t, F t t = 0) (hn : ∀ a, 0 < E i a → a ∉ exc F H) : ∃ x, F x x = 2 := by
  obtain ⟨d,e,_⟩ := h.facts p.blue p.red p.mix
  obtain ⟨a,b,_,ia,ib,ja,jb,ab,ra,ri,rj,re⟩ := p.other_pair h hd he hz hn
  have r₁ := d.full hd
  have r₂ := d.full ((d.sym j i).trans hd)
  obtain ⟨v,hvi,hvb,_⟩ := p.witness ib (h.equal
    ((r₁.zero jb.symm jb.symm).trans (ri.zero jb.symm ab.symm).symm))
  obtain ⟨w,hwj,hwa,hw⟩ := p.witness ja (h.equal
    ((r₂.zero ia.symm ia.symm).trans (rj.zero ia.symm ab).symm))
  have hvw : v ≠ w := by
    intro hx
    subst w
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p.exclude (show E i j < D i j by omega) hvi hwj
    · have hh := ri.flip.pos
      have h0 := r₁.zero ja.symm ja.symm
      exact p.exclude (show D i a < E i a by omega) hvi hwa
  have v₁ := p.symm hvi
  have v₂ := p.symm hvb
  have dvw : D v w = 2 := d.force hw
    (by rw [r₂.val,ite_eq_left v₁]; norm_num)
    (by rw [ra.val,ite_eq_left v₂]; norm_num)
  have evw : E v w = 2 := e.force hw
    (by rw [rj.val,ite_eq_left v₁,ite_eq_left v₂]; norm_num)
    (by rw [re.val,ite_eq_left v₁,ite_eq_left v₂]; norm_num)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p.twin_centre hvw dvw evw
  · exact p.twin_centre hvw evw dvw

lemma singles_sparse : 25*(#(single F H):ℤ) ≤ q := by
  by_contra! hm
  have hp : ∃ x, F x x = 2 := by
    by_contra h
    have hn (i : X) : F i i = 0 := by
      have := p.blue.nn i i
      have := p.blue.upper i i
      have := p.no_light i
      have : F i i ≠ 2 := fun e => h ⟨i,e⟩
      omega
    obtain ⟨i,hi,hf,hg⟩ := p.picked hm
    obtain ⟨a,ha⟩ := p.double_edge hi (fun t _ => hn t)
    rcases ha with ⟨d,e⟩|⟨d,e⟩
    · exact h (p.twin_forced (Or.inl ⟨rfl,rfl⟩) d e hn hg)
    · exact h (p.twin_forced (Or.inr ⟨rfl,rfl⟩) d e hn hf)
  obtain ⟨s,hs⟩ := hp
  let pz : Zone q C s F H := ⟨p,hs⟩
  have h (v : X) (h : v ∈ single F H) : C v ⊆ active F H := by
    have hs := (mem_filter.mp h).2
    have hz (x : X) (hx : x ∈ C v) : F x x = 0 := by
      have := p.blue.nn x x
      by_contra he
      have := p.no_light x
      have := p.blue.upper x x
      have := p.fixed_all (show F x x = 2 by omega) (p.symm hx)
      omega
    obtain ⟨w,hh⟩ := p.double_edge hs hz
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hh with ⟨hd,he⟩|⟨hd,he⟩
    · exact pz.blocked (Or.inl ⟨rfl,rfl⟩) hd he hx
    · exact pz.blocked (Or.inr ⟨rfl,rfl⟩) hd he hx
  have := p.five _ _ (by have := p.active_size; have := p.large; omega) h
  have := p.large
  omega

lemma closed (h : same F H i = 2) (hp : 0 < F i j) : same F H j = 2 := by
  have eq := (p.match_iff _).mp h j
  have hn : 0 < cap F H j i := by
    unfold cap
    rw [p.blue.sym,p.red.sym,eq,min_self]
    omega
  have hl := hn.trans_le (single_le_sum (s:=univ) (f:=cap F H j)
    (fun a _ => p.common_nn j a) (mem_univ i))
  change 0 < same F H j at hl
  by_contra he
  have hj : same F H j = 1 := by have := p.high j;omega
  have hz (x : X) (hx : x ∈ C j) : F x x = 0 := by
    have := p.blue.nn x x
    have := p.no_light x
    have := p.blue.upper x x
    by_contra hm
    exact he (p.fixed_all (show F x x = 2 by omega) (p.symm hx))
  obtain ⟨a,ha⟩ := p.double_edge hj hz
  obtain ⟨t,ht⟩ := p.single_cap hj
  have h₁ : i = t := by
    rw [ht,dotAt] at hn
    split at hn <;> first | assumption | omega
  have h₂ : a = t := by
    have h₃ : 0 < cap F H j a := by unfold cap; rcases ha with ha|ha <;> omega
    rw [ht,dotAt] at h₃
    split at h₃ <;> first | assumption | omega
  subst t a
  rw [p.blue.sym j i,p.red.sym j i] at ha
  rcases ha with ha|ha <;> omega

lemma dense : ∃ B : Finset X, 9*q ≤ 10*(#B:ℤ) ∧
    (∀ i ∈ B, same F H i = 2) ∧ (∀ i ∈ B, ∀ j, 0 < F i j → j ∈ B) ∧
    (∀ s, F s s = 2 → Disjoint (C s) B) := by
  let S := univ.filter fun i => same F H i = 2
  have hs (i : X) (h : i ∈ S) : same F H i = 2 := (mem_filter.mp h).2
  have hc : 193*q ≤ 100*(#S:ℤ) := by
    have hh (i : X) : same F H i ≤ (if i ∈ single F H then 1 else 0) +
        (if i ∈ S then 2 else 0) := by
      have := p.high i
      simp only [single,S,mem_filter,mem_univ,true_and]
      split <;> split <;> omega
    have hu := sum_le_sum (s := univ) (fun i _ => hh i)
    rw [sum_add_distrib,← sum_filter,← sum_filter] at hu
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at hu
    have := p.floor
    have := p.singles_sparse
    omega
  have he (i : X) (hi : i ∈ S) (j : X) (hj : 0 < F i j) : j ∈ S :=
    mem_filter.mpr ⟨mem_univ _,p.closed (hs i hi) hj⟩
  by_cases hh : ∃ s, F s s = 2
  · obtain ⟨s,hf⟩ := hh
    refine ⟨S \ C s,?_,fun i hi => hs i (mem_sdiff.mp hi).1,?_,?_⟩
    · have := le_card_sdiff (C s) S
      have := p.deg s
      have := p.large
      omega
    · intro i hi j hj
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      let pz : Zone q C s F H := ⟨p,hf⟩
      exact mem_sdiff.mpr ⟨he i h₁ j hj,pz.across p.blue hf h₂ hj⟩
    · intro x hx
      rw [p.fixed_unique hx hf]
      exact disjoint_sdiff_self_right
  exact ⟨S,by omega,hs,he,fun s h => (hh ⟨s,h⟩).elim⟩

end Trio
end Twin

end
end HMY
