module

public import HMY.TwinGuard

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

lemma one_in_fibre (d : Layer C D) (h : D s s = 2) (hj : Pt C s j)
    (hh : D j j = 1) (hb : Child C s j b) (hw : Child C s j w) (hv : Child C s j v)
    (hw' : 0 < D b w) (hv' : 0 < D b v) : w = v := by
  by_contra hn
  have r := d.both hw' hv' hn
  have he := p.fibre d h hj hj hb
  rw [r.val,ite_eq_left hw.2,ite_eq_left hv.2,hh] at he
  omega

/-- In the two selected coordinates, at least one partner has both of
the within-class shifts. The excluded choices form two small sets. -/
lemma shift (d : Layer C D) (h : D s s = 2) (hi : Pt C s i) (hj : Pt C s j)
    (hn : i ≠ j) (r : Row D j j i) (hx : x ∉ C s)
    (ha : Child C s i a) (hb : Child C s j b) (hax : a ∈ C x) (hbx : b ∈ C x)
    (hu : Child C s i u) (hv : Child C s j v) (hua : 0 < D a u) (hvb : 0 < D b v)
    (hg : ∀ y, 0 < D x y → y ∉ ban C D i) :
    ∃ y, 0 < D x y ∧ y ∈ C u ∧ y ∈ C v := by
  obtain ⟨y,hy,hyx⟩ := d.meets ((d.symp hua).trans_le (d.sees hax u))
  refine ⟨y,hyx,hy,?_⟩
  obtain ⟨w,hw,hwy⟩ := p.coordinate (p.across d h hx hyx) hj
  obtain ⟨z,hzx,hwz⟩ := d.meets (hyx.trans_le (d.sees (p.symm hwy) x))
  obtain ⟨t,ht,hzt⟩ := p.tag (p.across d h (p.outside hj hw) hwz)
  have hjt := p.project d h hj ht hw hzt hwz
  rcases r.mem hjt with e|e
  · subst t
    have he := p.only hx hj hzt hb hzx hbx
    subst z
    have hew := p.one_in_fibre d h hj (r.one hn.symm) hb hw hv (d.symp hwz) hvb
    subst w
    exact p.symm hwy
  · subst t
    have he := p.only hx hi hzt ha hzx hax
    subst z
    exact (hg y hyx (p.banned ha.2 (Or.inr hua) (d.symp hwz)
      (p.dist hi hj hn hu hw) hy (p.symm hwy))).elim

/-- No pair of commuting two-factors can give the near-endpoint defect. -/
theorem impossible : False := by
  obtain ⟨i,hi,hl⟩ := p.pick_loop
  obtain ⟨j,hj,hn,ri⟩ := p.first_partner hi hl
  have rj := p.partner hi hj hn ri
  have rj' := p.match_row (p.core_two hj.2) rj
  obtain ⟨x,hx,hz,hf,hg⟩ := p.guard i
  obtain ⟨a,ha,hax⟩ := p.coordinate hx hi
  obtain ⟨b,hb,hbx⟩ := p.coordinate hx hj
  obtain ⟨u,hu,hua⟩ := p.lift p.blue p.anchor hi hi ha ri.pos
  obtain ⟨v,hv,hvb⟩ := p.lift p.blue p.anchor hj hj hb rj.pos
  obtain ⟨y,hfy,hyu,hyv⟩ := p.shift p.blue p.anchor hi hj hn rj hx ha hb hax hbx
    hu hv hua hvb hf
  have hu' : 0 < H a u := (p.sibling hi ha hu) ▸ hua
  have hv' : 0 < H b v := (p.sibling hj hb hv) ▸ hvb
  obtain ⟨z,hgz,hzu,hzv⟩ := p.shift p.red p.fixed_red hi hj hn rj' hx ha hb hax hbx
    hu hv hu' hv' hg
  have huv := p.dist hi hj hn hu hv
  have hco : #(C u ∩ C v) ≤ 1 := by
    have he := p.code _ _ huv
    have h' : ¬0 < H u v := fun h => hg z hgz (p.banned hu.2 (Or.inl rfl) h huv hzu hzv)
    have := p.blue.nn u v
    omega
  have he := card_le_one.mp hco y (mem_inter.mpr ⟨hyu,hyv⟩) z (mem_inter.mpr ⟨hzu,hzv⟩)
  subst z
  exact p.disj hz hfy hgz

end Duo
end Twin

end
end HMY
