module

public import HMY.TrioFibre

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
namespace Zone
variable (p : Zone q C s F H)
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

lemma dist (hi : Pt C s i) (hj : Pt C s j) (hn : i ≠ j)
    (hx : Child C s i x) (hy : Child C s j y) : x ≠ y := by
  intro e
  subst y
  exact hn (p.label hx.1 hi.2 hj.2 hx.2 hy.2)

lemma ban_size (d : Layer C D) (i : X) : (#(ban C D i):ℤ) ≤ (q+1)*27 := by
  rw [← p.deg i]
  apply union_bound
  intro a _
  have hh := d.tri_le a
  apply le_trans _ (show (#(tri D a):ℤ)*9 ≤ 27 by omega)
  apply union_bound
  intro b _
  apply le_trans _ (show (#(tri D a):ℤ)*3 ≤ 9 by omega)
  apply union_bound
  intro c _
  split
  · simp
  · exact p.code_le (by assumption)

lemma banned {c : X} (ha : a ∈ C i) (hb : b = a ∨ 0 < D a b)
    (hc : 0 < D a c) (hn : b ≠ c) (hyb : y ∈ C b) (hyc : y ∈ C c) :
    y ∈ ban C D i := by
  have hb' : b ∈ tri D a := by simpa [tri] using hb
  have hc' : c ∈ tri D a := by simp [tri,hc]
  apply mem_biUnion.mpr
  refine ⟨a,ha,mem_biUnion.mpr ⟨b,hb',mem_biUnion.mpr ⟨c,hc',?_⟩⟩⟩
  rw [ite_eq_right hn]
  exact mem_inter.mpr ⟨hyb,hyc⟩

lemma guard (i : X) : ∃ x, x ∉ C s ∧ same F H x = 0 ∧
    (∀ y, 0 < F x y → y ∉ ban C F i) ∧ (∀ y, 0 < H x y → y ∉ ban C H i) := by
  let A := reach F (ban C F i)
  let B := reach H (ban C H i)
  have ha : (#A:ℤ) ≤ (q+1)*54 := by
    have h1 := p.ban_size p.blue i
    have h2 := p.blue.reach_le (ban C F i)
    unfold A
    omega
  have hb : (#B:ℤ) ≤ (q+1)*54 := by
    have h1 := p.ban_size p.red i
    have h2 := p.red.reach_le (ban C H i)
    unfold B
    omega
  have hn : ¬(univ : Finset X) ⊆ active F H ∪ (A ∪ B) := by
    intro hs
    have ht := (card_le_card hs).trans (card_union_le _ _)
    rw [card_univ] at ht
    have := card_union_le A B
    have := p.active_size
    have := p.size
    have := p.large
    have : 1000*q ≤ q^2 := by nlinarith [p.large]
    omega
  obtain ⟨x,_,hx⟩ := not_subset.mp hn
  rw [mem_union,mem_union] at hx
  have hz : same F H x = 0 := by
    have := p.low x
    by_contra he
    exact hx (Or.inl (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  refine ⟨x,fun h => by have := p.core_two h; omega,hz,?_,?_⟩
  · exact fun y hy hm => hx (Or.inr (Or.inl (p.blue.at_reach hy hm)))
  · exact fun y hy hm => hx (Or.inr (Or.inr (p.red.at_reach hy hm)))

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

theorem no_pair (hi : Pt C s i) (hj : Pt C s j) (hn : i ≠ j)
    (ri : Row F i i j) (rj : Row F j j i) : False := by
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
end Zone
end Twin

end
end HMY
