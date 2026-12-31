module

public import HMY.Spokes

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {Q : Board X X} {w b x y z i : X} {T : Finset X} {c : X → X}

def delEdges (Q A : Board X X) (w : X) := sheet (mute Q w) \ sheet A

def triangleIn (F : Finset (X × X)) : Prop :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x,y) ∈ F ∧ (x,z) ∈ F ∧ (y,z) ∈ F

namespace ReturnColors
variable (r : ReturnColors q Q A w T c)
include r

lemma forced_edge {j : X} (hc : 3 ≤ #(T.image c)) (hb : b ∈ T) (ho : b ∉ Q w)
    (hi : i ∈ (T.image c).erase (c b)) (hj : j ∈ (T.image c).erase (c b))
    (hne : i ≠ j) (hx : Spoke Q A w T c x i) (hy : Spoke Q A w T c y j) :
    x ≠ y ∧ (x,y) ∈ delEdges Q A w := by
  obtain ⟨hm,hn⟩ := r.link_spokes hc hb ho hi hj hne hx hy
  exact ⟨(r.p.simple.ne hm).symm,mem_sdiff.mpr
    ⟨mem_sheet.mpr (mem_mute.mpr ⟨hm,r.outside hx.mem,r.outside hy.mem⟩),
      fun h => hn (mem_sheet.mp h)⟩⟩

lemma root_absolute (p : PlaneData q Q B) (hw : w ∈ loops B)
    (hb : b ∈ T) (ho : b ∉ Q w) : #(T.image c) ≤ 2 := by
  by_contra! h
  have hc : 3 ≤ #(T.image c) := by omega
  have hl : #((T.image c).erase (c b)) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    obtain ⟨x,hx⟩ := r.all_spokes hc hb ho hi
    obtain ⟨y,hy⟩ := r.all_spokes hc hb ho hj
    have he := (r.link_spokes hc hb ho hi hj hn hx hy).1
    exact p.l.none_absolute (r.absolute_spoke p hw hc hb ho hi hx) he
      (r.absolute_spoke p hw hc hb ho hj hy)
  have := card_erase_add_one (mem_image_of_mem c hb)
  omega

lemma no_five (hb : b ∈ T) (ho : b ∉ Q w) : #(T.image c) ≤ 4 := by
  by_contra! hh
  have hc : 3 ≤ #(T.image c) := by omega
  have := card_erase_add_one (mem_image_of_mem c hb)
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hij,hik,hil,hjk,hjl,hkl⟩ :=
    four_card (s := (T.image c).erase (c b)) (by omega)
  obtain ⟨x,hx⟩ := r.all_spokes hc hb ho hi
  obtain ⟨y,hy⟩ := r.all_spokes hc hb ho hj
  obtain ⟨z,hz⟩ := r.all_spokes hc hb ho hk
  obtain ⟨u,hu⟩ := r.all_spokes hc hb ho hl
  exact (r.forced_edge hc hb ho hk hl hkl hz hu).1
    (r.p.simple.free.rect (r.forced_edge hc hb ho hi hj hij hx hy).1
      (r.link_spokes hc hb ho hi hk hik hx hz).1
      (r.link_spokes hc hb ho hi hl hil hx hu).1
      (r.link_spokes hc hb ho hj hk hjk hy hz).1
      (r.link_spokes hc hb ho hj hl hjl hy hu).1)

lemma cycle_forced (hb : b ∈ T) (ho : b ∉ Q w) (hh : 4 ≤ #(T.image c)) :
    triangleIn (delEdges Q A w) := by
  have hc : 3 ≤ #(T.image c) := by omega
  have := card_erase_add_one (mem_image_of_mem c hb)
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ :=
    triple_card (s := (T.image c).erase (c b)) (by omega)
  obtain ⟨x,hx⟩ := r.all_spokes hc hb ho hi
  obtain ⟨y,hy⟩ := r.all_spokes hc hb ho hj
  obtain ⟨z,hz⟩ := r.all_spokes hc hb ho hk
  obtain ⟨h1,h2⟩ := r.forced_edge hc hb ho hi hj hij hx hy
  obtain ⟨h3,h4⟩ := r.forced_edge hc hb ho hi hk hik hx hz
  obtain ⟨h5,h6⟩ := r.forced_edge hc hb ho hj hk hjk hy hz
  exact ⟨x,y,z,h1,h3,h5,h2,h4,h6⟩

end ReturnColors

end
end HMY
