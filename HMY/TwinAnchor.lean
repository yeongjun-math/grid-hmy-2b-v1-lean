module

public import HMY.TwinQuartet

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

lemma match_row (hi : same F H i = 2) (r : Row F i a b) : Row H i a b := by
  intro j
  rw [← (p.match_iff _).mp hi j,r j]

lemma pass (hi : same F H i = 2) (r : Row F i a b) (ha : same F H a = 2) :
    same F H b = 2 := by
  apply (p.match_iff _).mpr
  intro j
  have h := p.mix.exchange r (p.match_row hi r) j
  rw [p.red.sym j a,p.blue.sym j a,(p.match_iff _).mp ha j] at h
  rw [p.blue.sym b j,p.red.sym b j]
  omega

lemma double_loop (h : F v v = 2) : v = s := by
  have he := p.blue.full h
  have hs : C v ⊆ C s := by
    intro x hx
    have hp := p.blue.sees (p.symm hx) v
    rw [he.two] at hp
    have hh (t : X) : F x t ≤ H x t := by
      by_contra! hm
      have hn := p.red.nn x t
      have ht := p.blue.sees_all hp (show 0 < F x t by omega)
      exact p.exclude hm (p.symm hx) (p.symm ht)
    have hd : same F H x = 2 := by
      unfold same cap
      simp_rw [min_eq_left (hh _)]
      exact p.blue.total _
    exact p.two_place hd
  by_contra hn
  have := p.code_le hn
  rw [inter_eq_left.mpr hs,p.deg] at this
  have := p.large
  omega

lemma anchor_heavy (h : 0 < F s s) : F s s = 2 := by
  have hm := p.loop_two h
  have ht := p.blue.upper s s
  by_contra hn
  obtain ⟨w,hw,r⟩ := p.blue.one (show F s s = 1 by omega)
  have hv := p.pass hm r hm
  have hs := p.two_place hv
  have ha := p.blue.symp r.flip.pos
  obtain ⟨y,ry⟩ := p.blue.row ha
  have hy := p.two_place (p.pass hv ry hm)
  have he := p.blue.cross s w
  have hw' : w ∉ C w := fun e => hw ((p.lone _).mp e).symm
  rw [ry.val,r.val,ite_eq_left p.self,ite_eq_left hy,ite_eq_left (p.symm hs),
    ite_eq_right hw'] at he
  omega

lemma any_loop (h : 0 < F v v) : F s s = 2 := by
  have hm := p.loop_two h
  have ht := p.blue.upper v v
  by_cases he : F v v = 2
  · rwa [← p.double_loop he]
  obtain ⟨w,hw,r⟩ := p.blue.one (show F v v = 1 by omega)
  have hv := p.two_place hm
  have hs := p.two_place (p.pass hm r hm)
  have hh : ∑ y ∈ C s, cap F H v y = 2 := by
    rw [sum_congr rfl (fun y hy => p.in_nbr hv hy),r.val,ite_eq_left hv,ite_eq_left hs]
    norm_num
  have hu : 0 < ∑ y ∈ C s, cap F H w y := by
    have h' := p.common_sym v w
    rw [p.in_nbr hv hs] at h'
    exact ((h' ▸ r.flip.pos : 0 < cap F H w v)).trans_le
      (single_le_sum (f := cap F H w) (fun t _ => p.common_nn w t) hv)
  have hh' := sum_le_sum_of_subset_of_nonneg
    (s := ({v,w} : Finset X)) (t := C s) (f := fun x => ∑ y ∈ C s, cap F H x y)
    (show ({v,w} : Finset X) ⊆ C s by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption) (fun x _ _ => sum_nonneg fun t _ => p.common_nn x t)
  rw [sum_insert (by simp [hw]),sum_singleton,hh] at hh'
  apply p.anchor_heavy
  by_contra! h'
  have hzero := p.diag_free (show F s s = 0 by have := p.blue.nn s s; omega)
  unfold inner at hzero
  omega

lemma twin_centre (hn : v ≠ w) (f : F v w = 2) (g : H v w = 2) : F s s = 2 := by
  have hv := p.blue.full f
  have hw := p.blue.full ((p.blue.sym w v).trans f)
  have hv₂ := (p.match_iff _).mpr (fun j => (hv j).trans ((p.red.full g) j).symm)
  have hw₂ := (p.match_iff _).mpr (fun j =>
    (hw j).trans ((p.red.full ((p.red.sym w v).trans g)) j).symm)
  obtain ⟨x,_,_,hx⟩ := p.witness hn (f.trans g.symm)
  have sv := p.symm (p.two_place hv₂)
  have sw := p.symm (p.two_place hw₂)
  obtain ⟨y,hy⟩ := p.blue.get s
  have hi := p.blue.sees (p.two_place hw₂) v
  have hj := p.blue.sees (p.two_place hv₂) w
  rw [hv.two] at hi
  rw [hw.two] at hj
  have hys := (hx y (p.blue.sees_all hi hy) (p.blue.sees_all hj hy)).trans (hx s sv sw).symm
  exact p.anchor_heavy (hys ▸ hy)

end Duo
end Twin

end
end HMY
