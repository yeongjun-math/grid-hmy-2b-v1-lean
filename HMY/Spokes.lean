module

public import HMY.Bridge
public import HMY.PolarPaths
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {Q : Board X X} {w b x y z u v i j : X} {T : Finset X} {c : X → X}

/-- A retained edge from an outside point x to a point of color i
in the original neighborhood. -/
structure Spoke (Q A : Board X X) (w : X) (T : Finset X) (c : X → X) (x i : X) : Prop where
  mem : x ∈ T
  out : x ∉ Q w
  endpt : ∃ a ∈ A x ∩ T, a ∈ Q w ∧ c a = i

namespace ReturnColors
variable (r : ReturnColors q Q A w T c)
include r

lemma in_star (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (hx : x ∈ T) (hn : c x ≠ c b) : x ∈ Q w := by
  by_contra h
  exact hn (r.monochrome hc hx h hb ho)

lemma missed_spoke (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (hx : x ∈ T) (hn : c x ≠ c b) (hm : ¬∃ z, Spoke Q A w T c z (c x)) :
    ∃ z ∈ A x ∩ T, z ∈ Q b ∧ z ∈ Q w ∧ c z = c b := by
  rcases r.bridge hb ho hx hn.symm with ⟨y,hy,he⟩|⟨z,hz,he,ht⟩
  · exact False.elim (hm ⟨b,hb,ho,y,hy,r.in_star hc hb ho (mem_inter.mp hy).2
      (fun h => hn (he.symm.trans h)),he⟩)
  · refine ⟨z,hz,he,?_,ht⟩
    by_contra ho'
    exact hm ⟨z,(mem_inter.mp hz).2,ho',x,mem_inter.mpr ⟨r.a.flip (mem_inter.mp hz).1,hx⟩,
      r.in_star hc hb ho hx hn,rfl⟩

lemma all_spokes (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (hi : i ∈ (T.image c).erase (c b)) : ∃ z, Spoke Q A w T c z i := by
  obtain ⟨hi,ht⟩ := mem_erase.mp hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  by_contra hm
  have no (y : X) (hy : y ∈ T) (hn : c y ≠ c b) : ¬∃ z, Spoke Q A w T c z (c y) := by
    rintro ⟨z,hz⟩
    have he := r.monochrome hc hz.mem hz.out hb ho
    obtain ⟨a,ha,ha',hca⟩ := hz.endpt
    obtain ⟨v,_,hv,hv',hcv⟩ := r.missed_spoke hc hz.mem hz.out hx
      (fun h => hi (h.trans he)) hm
    have haz := (mem_mute.mp (r.en z (mem_inter.mp ha).1)).1
    have hev := r.p.simple.free.rect (r.outside hz.mem) haz hv ha' hv'
    exact hn (hca.symm.trans ((congrArg c hev).trans (hcv.trans he)))
  have hsub : T.image c ⊆ {c b,c x} := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    by_cases hn : c y = c b
    · exact mem_insert.mpr (Or.inl hn)
    obtain ⟨a,ha,h1,h2,_⟩ := r.missed_spoke hc hb ho hx hi hm
    obtain ⟨v,hv,h3,h4,_⟩ := r.missed_spoke hc hb ho hy hn (no y hy hn)
    have e := r.p.simple.free.rect (r.outside hb) h1 h3 h2 h4
    subst v
    have hyx := r.once a y x (r.a.flip (mem_inter.mp hv).1) hy
      (r.a.flip (mem_inter.mp ha).1) hx
    exact mem_insert_of_mem (mem_singleton.mpr (congrArg c hyx))
  have := card_le_card hsub
  have := card_insert_le (c b) {c x}
  rw [card_singleton] at this
  omega

lemma link_spokes (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (_hi : i ∈ (T.image c).erase (c b)) (hj : j ∈ (T.image c).erase (c b))
    (hne : i ≠ j) (hx : Spoke Q A w T c x i) (hy : Spoke Q A w T c y j) :
    y ∈ Q x ∧ y ∉ A x := by
  obtain ⟨a,ha,_,hca⟩ := hx.endpt
  obtain ⟨v,hv,hv',hcv⟩ := hy.endpt
  have ha' := mem_inter.mp ha
  have hv'₁ := mem_inter.mp hv
  have hcn : c x ≠ c v := by
    have := r.monochrome hc hx.mem hx.out hb ho
    exact fun e => (mem_erase.mp hj).1 (hcv.symm.trans (e.symm.trans this))
  have hu : ¬Looks A T c x v := fun h =>
    hne (hca.symm.trans ((r.same_look (x := x) (y := a) ⟨a,ha,rfl⟩ h).trans hcv))
  obtain ⟨z,hz,hz',_⟩ := (r.bridge hx.mem hx.out hv'₁.2 hcn).resolve_left hu
  have he := r.once v z y (mem_inter.mp hz).1 (mem_inter.mp hz).2 (r.a.flip hv'₁.1) hy.mem
  refine ⟨he ▸ hz',?_⟩
  intro ht
  have hey := r.once y x v (r.a.flip ht) hx.mem hv'₁.1 hv'₁.2
  exact hx.out (hey.symm ▸ hv')

lemma absolute_spoke (p : PlaneData q Q B) (hw : w ∈ loops B)
    (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (hi : i ∈ (T.image c).erase (c b)) (hx : Spoke Q A w T c x i) : x ∈ loops B := by
  obtain ⟨y,hy,hy',hcy⟩ := hx.endpt
  obtain ⟨hxy,hyt⟩ := mem_inter.mp hy
  have hne : c x ≠ c y := by
    have := r.monochrome hc hx.mem hx.out hb ho
    exact fun e => (mem_erase.mp hi).1 (hcy.symm.trans (e.symm.trans this))
  have hn := (r.a.ne hxy).symm
  have hmiss := regular_miss p.l.free p.reg (h:=0) (by have := p.size; omega) x
  have hm : (B x ∩ B y).Nonempty := by
    by_contra! hh
    have hh' := card_pos.mpr (show (miss B x).Nonempty from
      ⟨y,mem_miss.mpr ⟨hn.symm,hh⟩⟩)
    omega
  obtain ⟨z,hz⟩ := hm
  obtain ⟨h1,h2⟩ := mem_inter.mp hz
  by_contra no
  have zx : z ≠ x := fun e => no (mem_loops.mpr (e ▸ h1))
  have zy : z ≠ y := fun e => p.l.none_absolute hw hy' (mem_loops.mpr (e ▸ h2))
  have hxz := p.l.off h1 zx
  have zw : z ≠ w := fun e => hx.out (p.l.simple.flip (e ▸ hxz))
  exact r.no_third_point hx.mem hyt hne hxy zw hxz (p.l.off h2 zy)

end ReturnColors

end
end HMY
