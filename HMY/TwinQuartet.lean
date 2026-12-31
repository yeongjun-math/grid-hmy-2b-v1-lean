module

public import HMY.TwinParity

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

lemma turn (d : Layer C D) (e : Layer C E) (p : Mix D E) (he : ∀ t, D t t = E t t)
    (hna : i ≠ a) (hab : a ≠ b) (ra : Row D i i a) (rb : Row E i i b) :
    Row D a a i ∧ E a a = 1 := by
  have h := p.exchange ra rb a
  rw [e.sym a i,d.sym a i,rb.zero hna.symm hab,ra.flip.one hna.symm] at h
  have ha := e.nn a a
  have hb := d.nn a b
  have r := d.both (show 0 < D a a by have := he a; omega) (d.symp ra.flip.pos) hna.symm
  exact ⟨r,(he a).symm.trans (r.one hna.symm)⟩

structure Box (F H : Wt X) (i a b j : X) : Prop where
  ia : i ≠ a
  ib : i ≠ b
  ab : a ≠ b
  aj : a ≠ j
  ij : i ≠ j
  bj : b ≠ j
  fi : Row F i i a
  gi : Row H i i b
  fa : Row F a a i
  ga : Row H a a j
  fb : Row F b b j
  gb : Row H b b i
  fj : Row F j j b
  gj : Row H j j a

lemma cross_pos (d : Layer C D) (h : a ∈ C x) (r : 0 < D i a)
    (ry : Row D x y z) (hn : y ∉ C i) : z ∈ C i := by
  have h' := d.sees h i
  rw [ry.val,ite_eq_right hn] at h'
  split at h'
  · assumption
  omega

namespace Duo
variable (p : Duo q C s F H)
include p

lemma open_loop (hi : same F H i = 1) (hl : 0 < F i i) :
    ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ Row F i i a ∧ Row H i i b := by
  have ht := p.common_le i i
  rw [p.common_diag] at ht
  have he : F i i = 1 := by omega
  obtain ⟨a,hai,ra⟩ := p.blue.one he
  obtain ⟨b,hbi,rb⟩ := p.red.one ((p.diag i).symm.trans he)
  refine ⟨a,b,hai,hbi,fun e => ?_,ra,rb⟩
  subst b
  have := (p.match_iff i).mpr (fun j => (ra j).trans (rb j).symm)
  omega

lemma quartet (hi : same F H i = 1) (hl : 0 < F i i) :
    ∃ a b j, Box F H i a b j := by
  obtain ⟨a,b,h₁,h₂,h₃,ra,rb⟩ := p.open_loop hi hl
  obtain ⟨fa,ha⟩ := turn p.blue p.red p.mix p.diag h₁ h₃ ra rb
  obtain ⟨hb,fb⟩ := turn p.red p.blue p.mix.flip (fun t => (p.diag t).symm)
    h₂ h₃.symm rb ra
  obtain ⟨j,h₄,rj⟩ := p.red.one ha
  have h₅ : i ≠ j := by
    intro e
    subst j
    have := rj.flip.pos
    rw [p.red.sym,rb.zero h₁.symm h₃] at this
    omega
  have h₆ : b ≠ j := by
    intro e
    subst j
    have := rj.flip.pos
    rw [p.red.sym,hb.zero h₃ h₁.symm] at this
    omega
  have hbj : 0 < F b j := by
    have h := p.mix.exchange ra rb j
    rw [p.red.sym j i,p.red.sym j a,p.blue.sym j i,p.blue.sym j b,
      rb.zero h₅.symm h₆.symm,ra.zero h₅.symm h₄.symm] at h
    have := rj.flip.pos
    omega
  have bj := p.blue.both (show 0 < F b b by omega) hbj h₆
  obtain ⟨fj,hj⟩ := turn p.red p.blue p.mix.flip (fun t => (p.diag t).symm)
    h₄ h₅.symm rj fa
  have aj := p.blue.both (show 0 < F j j by omega) (p.blue.symp hbj) h₆.symm
  exact ⟨a,b,j,h₁,h₂,h₃,h₄,h₅,h₆,ra,rb,fa,rj,bj,hb,aj,fj⟩


lemma full_not_box (r : Box F H i a b j) (h : F x x > 0)
    (e : ∀ t, F x t = H x t) : False := by
  have xi : x ≠ i := by
    intro ex
    subst x
    have := e a
    rw [r.fi.flip.one r.ia.symm,r.gi.zero r.ia.symm r.ab] at this
    omega
  have xa : x ≠ a := by
    intro ex
    subst x
    have := e i
    rw [r.fa.flip.one r.ia,r.ga.zero r.ia r.ij] at this
    omega
  have xb : x ≠ b := by
    intro ex
    subst x
    have := e i
    rw [r.fb.zero r.ib r.ij,r.gb.flip.one r.ib] at this
    omega
  have xj : x ≠ j := by
    intro ex
    subst x
    have := e b
    rw [r.fj.flip.one r.bj,r.gj.zero r.bj r.ab.symm] at this
    omega
  have hs : ({x,i,a,b,j} : Finset X) ⊆ loopF F := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases ht with h'|h'|h'|h'|h'
    · rwa [h']
    · rw [h']; exact r.fi.pos
    · rw [h']; exact r.fa.pos
    · rw [h']; exact r.fb.pos
    · rw [h']; exact r.fj.pos
  have hc := (card_le_card hs).trans p.loops_le
  simp [xi,xa,xb,xj,r.ia,r.ib,r.ij,r.ab,r.aj,r.bj] at hc

lemma no_box (r : Box F H i a b j) : False := by
  have ni : H i a < F i a := by
    rw [r.gi.zero r.ia.symm r.ab]
    exact r.fi.flip.pos
  have nj : H j b < F j b := by
    rw [r.gj.zero r.bj r.ab.symm]
    exact r.fj.flip.pos
  obtain ⟨x,hxi,hxj,hx⟩ := p.witness r.ij
    ((r.fi.zero r.ij.symm r.aj.symm).trans (r.gi.zero r.ij.symm r.bj.symm).symm)
  have hxa := p.exclude ni hxi
  have hxb := p.exclude nj hxj
  have hi := p.red.sees (p.symm hxi) i
  obtain ⟨y,hyi,hy⟩ := p.red.meets (r.gi.pos.trans_le hi)
  obtain ⟨z,hz⟩ := p.red.row hy
  have hyb : y ∉ C b := by
    intro hb
    have hc := p.red.cross y b
    rw [r.gb.val,ite_eq_left (p.symm hb),ite_eq_left (p.symm hyi)] at hc
    exact hxb (p.red.sees_all (show 2 ≤ ∑ t ∈ C b, H y t by omega) (p.red.symp hy))
  have hzb := cross_pos p.red (p.symm hxi) r.gb.flip.pos hz hyb
  have hzj : z ∉ C j := fun h => p.exclude nj h hzb
  have hyj := cross_pos p.red (p.symm hxj) r.gj.pos hz.flip hzj
  have ey := hx y hyi hyj
  subst y
  have hza := cross_pos p.red (p.symm hxj) r.ga.flip.pos hz hxa
  have hxz : x ≠ z := fun h => hxb (h.symm ▸ hzb)
  have htx : F x x = 1 := (p.diag x).trans (hz.one hxz)
  obtain ⟨w,_,hw⟩ := p.blue.one htx
  have hwa := cross_pos p.blue (p.symm hxi) r.fa.flip.pos hw hxa
  have hwb := cross_pos p.blue (p.symm hxj) r.fb.flip.pos hw hxb
  obtain ⟨_,_,_,uni⟩ := p.witness r.ab
    ((r.fa.zero r.ab.symm r.ib.symm).trans (r.ga.zero r.ab.symm r.bj).symm)
  have ew := (uni w hwa hwb).trans (uni z hza hzb).symm
  subst w
  exact p.full_not_box r hw.pos (fun t => (hw t).trans (hz t).symm)

lemma loop_two (hl : 0 < F i i) : same F H i = 2 := by
  have hm := p.common_le i i
  rw [p.common_diag] at hm
  have := p.high i
  by_contra hn
  obtain ⟨a,b,j,r⟩ := p.quartet (show same F H i = 1 by omega) hl
  exact p.no_box r

end Duo
end Twin

end
end HMY
