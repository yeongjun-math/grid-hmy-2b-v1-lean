module

public import HMY.TwinFibre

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
namespace Duo
variable (p : Duo q C s F H)
include p

lemma blocked (h : Colors F H D E) (hd : D v w = 2) (he : E v w = 1)
    (hx : x ∈ C v) : 0 < same F H x := by
  obtain ⟨d,e,_⟩ := h.facts p.blue p.red p.mix
  have dh : D s s = 2 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | exact p.anchor | exact p.fixed_red
  have eh : E s s = 2 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | exact p.anchor | exact p.fixed_red
  by_contra! hh
  have hz : same F H x = 0 := by have := p.low x; omega
  have hx' : x ∉ C s := fun ht => by have := p.core_two ht; omega
  have hw' : w ∉ C s := by
    intro hw
    have hf := p.core hw v
    rw [p.blue.sym w v,p.red.sym w v] at hf
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hd' := d.sees (p.symm hx) w
  have he' := e.sees (p.symm hx) w
  rw [d.sym w v,hd] at hd'
  rw [e.sym w v,he] at he'
  obtain ⟨y,hy,hey⟩ := e.meets (show 0 < ∑ t ∈ C w, E x t by omega)
  obtain ⟨i,hi,hxi⟩ := p.tag hx'
  obtain ⟨j,hj,hyj⟩ := p.tag (p.across e eh hx' hey)
  have hm := p.project e eh hi hj hxi hyj hey
  have ht : 0 < D i j := by
    have := p.core hi.2 j
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨z,hzj,hdz⟩ := p.lift d dh hi hj hxi ht
  have heq := p.only hw' hj hyj hzj hy (d.sees_all hd' hdz)
  subst z
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p.disj hz hdz hey
  · exact p.disj hz hey hdz

lemma pick_loop : ∃ i, Pt C s i ∧ F i i = 1 := by
  by_contra hn
  have hl (i : X) (h : 0 < F i i) : i = s := by
    by_contra he
    have hc := p.two_place (p.loop_two h)
    have hne := mt (p.double_loop (v := i)) he
    have := p.blue.upper i i
    exact hn ⟨i,⟨he,hc⟩,by omega⟩
  have h (v : X) (h : v ∈ single F H) : C v ⊆ active F H := by
    have hs := (mem_filter.mp h).2
    have hz (x : X) (hx : x ∈ C v) : F x x = 0 := by
      have := p.blue.nn x x
      by_contra he
      have hxs := hl x (by omega)
      subst x
      have := p.core_two (p.symm hx)
      omega
    obtain ⟨w,hh⟩ := p.double_edge hs hz
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hh with ⟨hd,he⟩|⟨hd,he⟩
    · exact p.blocked (Or.inl ⟨rfl,rfl⟩) hd he hx
    · exact p.blocked (Or.inr ⟨rfl,rfl⟩) hd he hx
  have := p.five _ _ (by have := p.active_size; have := p.large; omega) h
  have := p.single_size
  have := p.large
  omega

lemma dist (hi : Pt C s i) (hj : Pt C s j) (hn : i ≠ j)
    (hx : Child C s i x) (hy : Child C s j y) : x ≠ y := by
  intro e
  subst y
  exact hn (p.label hx.1 hi.2 hj.2 hx.2 hy.2)

lemma separated (hi : Pt C s i) (hj : Pt C s j) (hn : i ≠ j)
    (hl : 0 < F i i) (hx : Child C s i x) (hy : Child C s j y)
    (hg : 0 < H x y) : F x y = 0 := by
  have := p.blue.nn x y
  by_contra he
  obtain ⟨a,ha,hf⟩ := p.lift p.blue p.anchor hi hi hx hl
  have hy' := p.dist hi hj hn ha hy
  have he' : 0 < H x a := (p.sibling hi hx ha) ▸ hf
  have fr := p.blue.both hf (show 0 < F x y by omega) hy'
  have gr := p.red.both he' hg hy'
  have ht := (p.match_iff x).mpr (fun t => (fr t).trans (gr t).symm)
  exact p.outside hi hx (p.two_place ht)

lemma first_partner (hi : Pt C s i) (hl : F i i = 1) :
    ∃ j, Pt C s j ∧ i ≠ j ∧ Row F i i j := by
  obtain ⟨j,hn,r⟩ := p.blue.one hl
  have hjs := p.through p.blue p.anchor hi.2 r.flip.pos
  refine ⟨j,⟨?_,hjs⟩,hn,r⟩
  intro e
  subst j
  have := p.blue.symp r.flip.pos
  rw [(p.blue.full p.anchor).zero hi.1 hi.1] at this
  omega

lemma child_exists (hi : Pt C s i) : ∃ x, Child C s i x := by
  have hn : 0 < #((C i).erase s) := by
    rw [card_erase_of_mem (p.symm hi.2)]
    have := p.deg i
    have := p.large
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hn
  exact ⟨x,mem_erase.mp hx⟩

lemma partner (hi : Pt C s i) (hj : Pt C s j) (hn : i ≠ j) (r : Row F i i j) :
    Row F j j i := by
  obtain ⟨x,hx⟩ := p.child_exists hi
  obtain ⟨a,ha,hfa⟩ := p.lift p.blue p.anchor hi hi hx r.pos
  obtain ⟨b,hb,hfb⟩ := p.lift p.blue p.anchor hi hj hx r.flip.pos
  have hga : 0 < H x a := (p.sibling hi hx ha) ▸ hfa
  have hgj : 0 < H i j := (p.core hi.2 j) ▸ r.flip.pos
  obtain ⟨c,hc,hgc⟩ := p.lift p.red p.fixed_red hi hj hx hgj
  obtain ⟨d,hd,hgd⟩ := p.lift p.red p.fixed_red hi hj ha hgj
  have rx := p.blue.both hfa hfb (p.dist hi hj hn ha hb)
  have ry := p.red.both hga hgc (p.dist hi hj hn ha hc)
  have eq := p.mix.exchange rx ry d
  rw [p.red.sym d a,p.blue.sym d a,p.separated hi hj hn r.pos ha hd hgd] at eq
  have hdc : 0 < F d c := by have := p.red.nn d b; omega
  have hjj := p.project p.blue p.anchor hj hj hd hc hdc
  exact p.blue.both hjj (p.blue.symp r.flip.pos) hn.symm

end Duo
end Twin

end
end HMY
