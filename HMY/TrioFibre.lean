module

public import HMY.TrioSpots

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

structure Zone (q : ℤ) (C : Board X X) (s : X) (F H : Wt X) : Prop
    extends Trio q C F H where
  anchor : F s s = 2

namespace Zone
variable (p : Zone q C s F H)
include p

lemma self : s ∈ C s := p.fixed_loop p.anchor

lemma fixed_red : H s s = 2 := (p.diag s).symm.trans p.anchor

lemma through (d : Layer C D) (h : D s s = 2) (hx : x ∈ C s)
    (ha : 0 < D x a) : a ∈ C s := by
  have hh := d.sees (p.symm hx) s
  rw [h] at hh
  exact d.sees_all hh ha

lemma across (d : Layer C D) (h : D s s = 2) (hx : x ∉ C s)
    (ha : 0 < D x a) : a ∉ C s :=
  fun he => hx (p.through d h he (d.symp ha))

lemma core_two (hi : i ∈ C s) : same F H i = 2 := by
  have hh (t : X) : F i t ≤ H i t := by
    by_contra! hm
    have hn := p.red.nn i t
    have ht := p.through p.blue p.anchor hi (show 0 < F i t by omega)
    exact p.exclude hm (p.symm hi) (p.symm ht)
  unfold same cap
  simp_rw [min_eq_left (hh _)]
  exact p.blue.total _

lemma core (hi : i ∈ C s) (j : X) : F i j = H i j :=
  (p.match_iff i).mp (p.core_two hi) j

lemma unique (hi : i ∈ C s) (hn : i ≠ j) (hx : x ∈ C i) (hx' : x ∈ C j)
    (hy : y ∈ C i) (hy' : y ∈ C j) : x = y := by
  obtain ⟨_,_,_,h⟩ := p.witness hn (p.core hi j)
  exact (h x hx hx').trans (h y hy hy').symm

lemma outside (hi : Pt C s i) (hx : Child C s i x) : x ∉ C s :=
  fun he => hx.1 (p.unique hi.2 hi.1 hx.2 he (p.symm hi.2) p.self)

lemma tag (hx : x ∉ C s) : ∃ i, Pt C s i ∧ Child C s i x := by
  have hn : s ≠ x := fun e => hx (e ▸ p.self)
  obtain ⟨i,hi,hi',_⟩ := p.witness hn (p.core p.self x)
  exact ⟨i,⟨fun e => hx (p.symm (e ▸ hi')),hi⟩,hn.symm,p.symm hi'⟩

lemma label (hx : x ≠ s) (hi : i ∈ C s) (hj : j ∈ C s)
    (hxi : x ∈ C i) (hxj : x ∈ C j) : i = j :=
  p.unique p.self (Ne.symm hx) hi (p.symm hxi) hj (p.symm hxj)

lemma sibling (hi : Pt C s i) (hx : Child C s i x) (hy : Child C s i y) :
    F x y = H x y := by
  by_cases e : x = y
  · subst y; exact p.diag _
  have hh : C x ∩ C y = {i} := by
    ext z
    refine ⟨fun hz => mem_singleton.mpr ?_,fun h => ?_⟩
    · obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
      by_contra hn
      exact e (p.unique hi.2 (Ne.symm hn) hx.2 (p.symm hz₁) hy.2 (p.symm hz₂))
    rw [mem_singleton.mp h]
    exact mem_inter.mpr ⟨p.symm hx.2,p.symm hy.2⟩
  have hn := p.code _ _ e
  rw [hh,card_singleton] at hn
  omega

lemma coordinate (hx : x ∉ C s) (hi : Pt C s i) : ∃ a, Child C s i a ∧ a ∈ C x := by
  have hn : i ≠ x := fun e => hx (e ▸ hi.2)
  obtain ⟨a,ha,hax,_⟩ := p.witness hn (p.core hi.2 x)
  exact ⟨a,⟨fun e => hx (p.symm (e ▸ hax)),ha⟩,hax⟩

lemma only (hx : x ∉ C s) (hi : Pt C s i) (ha : Child C s i a) (hb : Child C s i b)
    (hax : a ∈ C x) (hbx : b ∈ C x) : a = b :=
  p.unique hi.2 (fun e : i = x => hx (e ▸ hi.2)) ha.2 hax hb.2 hbx

lemma fibre (d : Layer C D) (h : D s s = 2)
    (hi : Pt C s i) (hj : Pt C s j) (hx : Child C s i x) :
    ∑ y ∈ C j, D x y = D i j := by
  rw [d.cross, d.sym i j]
  apply sum_eq_single_of_mem i (p.symm hx.2)
  intro y hy hn
  have := d.nn j y
  by_contra he
  have ht := p.through d h hj.2 (show 0 < D j y by omega)
  exact hn (p.label hx.1 ht hi.2 (p.symm hy) hx.2)

lemma project (d : Layer C D) (h : D s s = 2)
    (hi : Pt C s i) (hj : Pt C s j) (hx : Child C s i x) (hy : Child C s j y)
    (ha : 0 < D x y) : 0 < D i j := by
  rw [← p.fibre d h hi hj hx]
  exact ha.trans_le (single_le_sum (fun t _ => d.nn x t) hy.2)

lemma lift (d : Layer C D) (h : D s s = 2)
    (hi : Pt C s i) (hj : Pt C s j) (hx : Child C s i x)
    (ha : 0 < D i j) : ∃ y, Child C s j y ∧ 0 < D x y := by
  rw [← p.fibre d h hi hj hx] at ha
  obtain ⟨y,hy,hr⟩ := d.meets ha
  have hn := p.across d h (p.outside hi hx) hr
  exact ⟨y,⟨fun e => hn (e ▸ p.self),hy⟩,hr⟩

end Zone
end Twin

end
end HMY
