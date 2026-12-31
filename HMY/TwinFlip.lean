module

public import HMY.TwinAnchor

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

def reach (D : Wt X) (S : Finset X) := S.biUnion fun t => univ.filter (fun x => 0 < D t x)

lemma Layer.reach_le (d : Layer C D) (S : Finset X) : (#(reach D S):ℤ) ≤ (#S:ℤ)*2 := by
  let U := fun t => univ.filter (fun x => 0 < D t x)
  have hc (i : X) : (#(U i):ℤ) ≤ 2 := by
    have h := cost_of_set (s := U i) (a := 1) (d.nn i)
      (fun x hx => by have := (mem_filter.mp hx).2; omega)
    rw [d.total] at h
    omega
  have hh : (#(reach D S):ℤ) ≤ ∑ i ∈ S, (#(U i):ℤ) := by
    exact_mod_cast (card_biUnion_le (s := S) (t := U))
  exact hh.trans (isum_hi fun i _ => hc i)

lemma Layer.at_reach (d : Layer C D) {S : Finset X} (ha : 0 < D i j) (hs : j ∈ S) :
    i ∈ reach D S :=
  mem_biUnion.mpr ⟨j,hs,mem_filter.mpr ⟨mem_univ _,d.symp ha⟩⟩

lemma Layer.force (d : Layer C D) (h : ∀ y, y ∈ C i → y ∈ C j → y=w)
    (hi : 2 ≤ ∑ t ∈ C v, D i t) (hj : 2 ≤ ∑ t ∈ C v, D j t) : D v w = 2 := by
  rw [d.cross] at hi hj
  obtain ⟨x,y,r⟩ := d.splitRow v
  have hx := h x (d.sees_all hi r.pos) (d.sees_all hj r.pos)
  have hy := h y (d.sees_all hi r.flip.pos) (d.sees_all hj r.flip.pos)
  subst x y
  exact r.two

def Colors (F H D E : Wt X) : Prop := (D = F ∧ E = H) ∨ (D = H ∧ E = F)

lemma Colors.facts (h : Colors F H D E) (d : Layer C F) (e : Layer C H) (m : Mix F H) :
    Layer C D ∧ Layer C E ∧ Mix D E := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨d,e,m⟩
  · exact ⟨e,d,m.flip⟩

lemma Colors.equal (h : Colors F H D E) (r : D i j = E i j) : F i j = H i j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact r
  · exact r.symm

namespace Duo
variable (p : Duo q C s F H)
include p

lemma picked : ∃ i, same F H i = 1 ∧
    (∀ j, 0 < F i j → j ∉ exc F H) ∧ (∀ j, 0 < H i j → j ∉ exc F H) := by
  let S := exc F H
  have hn : ¬single F H ⊆ reach F S ∪ reach H S := by
    intro ht
    have := p.few
    have := p.single_size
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
    (hz : ∀ t, F t t = 0) (hn : ∀ a, 0 < E i a → a ∉ exc F H) : F s s = 2 := by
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

lemma anchor : F s s = 2 := by
  by_contra h
  have hn (i : X) : F i i = 0 := by
    have := p.blue.nn i i
    have ht := mt (p.any_loop (v := i)) h
    omega
  obtain ⟨i,hi,hf,hg⟩ := p.picked
  obtain ⟨a,ha⟩ := p.double_edge hi (fun t _ => hn t)
  rcases ha with ⟨d,e⟩|⟨d,e⟩
  · exact h (p.twin_forced (Or.inl ⟨rfl,rfl⟩) d e hn hg)
  · exact h (p.twin_forced (Or.inr ⟨rfl,rfl⟩) d e hn hf)

end Duo
end Twin

end
end HMY
