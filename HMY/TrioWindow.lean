module

public import HMY.TrioPair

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


lemma from_adjacent_pair (hn : u ≠ v) (ru : Row F u u v)
    (rv : Row F v v u) : False := by
  have hu := p.loop_two ru.pos
  obtain ⟨s,hsu,hsv,hz⟩ := p.witness hn ((p.match_iff _).mp hu v)
  have h := p.blue.force (v:=s) hz
    (by rw [ru.val,ite_eq_left (p.symm hsu),ite_eq_left (p.symm hsv)]; norm_num)
    (by rw [rv.val,ite_eq_left (p.symm hsu),ite_eq_left (p.symm hsv)]; norm_num)
  have qz : Zone q C s F H := ⟨p,h⟩
  refine qz.no_pair ⟨?_,p.symm hsu⟩ ⟨?_,p.symm hsv⟩ hn ru rv
  · intro e
    subst s
    have := ru.one hn
    omega
  · intro e
    subst s
    have := rv.one hn.symm
    omega

/-- A row over u, its common partner, and the excluded labels over v. -/
lemma safe_pair (hu : u ∉ C u) (hn : u ≠ v) (hv : v ≠ w) (ru : Row F u u v) :
    ∃ a b, a ∈ C u ∧ a ∉ C v ∧ b ∈ C u ∧ b ∉ C v ∧
      same F H b ≠ 2 ∧ 0 < F a b ∧ 0 < H a b ∧
      ∀ d, 0 < H b d → d ∈ C v → d ∉ C w := by
  let S := univ.filter fun x => same F H x = 2
  let B := C u ∩ C v
  let J := C v ∩ C w
  let T := B ∪ (S ∩ C u) ∪ reach H J
  have h₁ : #B ≤ 3 := by have := p.code_le hn; unfold B; omega
  have h₂ : #J ≤ 3 := by have := p.code_le hv; unfold J; omega
  have h₃ := p.hits hu S fun _ hx => (mem_filter.mp hx).2
  have h₄ : #T ≤ 18 := by
    have := p.red.reach_le J
    have := card_union_le B (S ∩ C u)
    have := card_union_le (B ∪ (S ∩ C u)) (reach H J)
    unfold T
    omega
  obtain ⟨a,ha,hx⟩ := not_subset.mp (show ¬ C u ⊆ B ∪ reach F T by
    intro he
    have := (card_le_card he).trans (card_union_le _ _)
    have := p.blue.reach_le T
    have := p.deg u
    have := p.large
    omega)
  have hav : a ∉ C v := fun h => hx (mem_union_left _ (mem_inter.mpr ⟨ha,h⟩))
  obtain ⟨b,hb,hf⟩ := p.blue.meets (show 0 < ∑ t ∈ C u, F a t by
    rw [p.blue.cross,ru.val,ite_eq_left (p.symm ha)]
    split <;> norm_num)
  have ht : b ∉ T := fun h => hx (mem_union_right _ (p.blue.at_reach hf h))
  have hg : F a b ≤ H a b :=
    le_of_not_gt fun h => p.exclude h (p.symm ha) (p.symm hb)
  simp only [T,B,mem_union,mem_inter,S,mem_filter,mem_univ,true_and] at ht
  exact ⟨a,b,ha,hav,hb,fun h => ht (.inl (.inl ⟨hb,h⟩)),
    fun h => ht (.inl (.inr ⟨h,hb⟩)),hf,hf.trans_le hg,
    fun _ hd hdv hdw => ht (.inr (p.red.at_reach hd (mem_inter.mpr ⟨hdv,hdw⟩)))⟩

lemma other_side (l : Layer C D) (ru : Row D u u v) (rv : Row D v u w)
    (ha : a ∈ C u) (ha' : a ∉ C v) (hb : b ∈ C u) (hb' : b ∉ C v)
    (hf : 0 < D a b) : ∃ c, Row D a b c ∧ c ∉ C u ∧ c ∈ C v := by
  obtain ⟨c,hr⟩ := l.row hf
  have h₁ := l.cross u a
  have h₂ := l.cross v a
  rw [hr.val,ru.val,ite_eq_left hb,ite_eq_left (p.symm ha),
    ite_eq_right (fun h => ha' (p.symm h))] at h₁
  rw [hr.val,rv.val,ite_eq_right hb',ite_eq_left (p.symm ha)] at h₂
  exact ⟨c,hr,fun h => by rw [ite_eq_left h] at h₁;omega,
    by by_contra hn;rw [ite_eq_right hn] at h₂;split at h₂ <;> omega⟩


lemma light_must_loop (hu : F u u = 1) : u ∈ C u := by
  by_contra hn
  obtain ⟨v,huv,ru⟩ := p.blue.one hu
  obtain ⟨w,rv⟩ := p.blue.row (p.blue.symp ru.flip.pos)
  have h₁ := p.loop_two ru.pos
  have h₂ := p.pass h₁ ru h₁
  have vw : v ≠ w := by
    intro he
    subst w
    exact p.from_adjacent_pair huv ru rv.flip
  obtain ⟨a,b,ha,ha',hb,hb',ht,hf,hg,hd⟩ := p.safe_pair hn huv vw ru
  obtain ⟨j,rf,_,_⟩ := p.other_side p.blue ru rv ha ha' hb hb' hf
  have gu := p.match_row h₁ ru
  have gv := p.match_row h₂ rv
  obtain ⟨c,rg,_,hc⟩ := p.other_side p.red gu gv ha ha' hb hb' hg
  obtain ⟨d,rd,hdu,hdv⟩ := p.other_side p.red gu gv hb hb' ha ha' (p.red.symp hg)
  have he := p.mix.exchange rf rg d
  have hdb : 0 < H d b := p.red.symp rd.flip.pos
  have hb₀ : F d b = 0 := by
    have hh := p.blue.nn d b
    by_contra h
    have hn' : a ≠ d := fun e => hdu (e ▸ ha)
    have hdr := p.blue.both (p.blue.symp hf) (p.blue.symp (show 0 < F d b by omega)) hn'
    exact ht ((p.match_iff _).mpr fun t => (hdr t).trans (rd t).symm)
  have hdc : 0 < F d c := by have := p.red.nn d j; omega
  have hc' := hdc.trans_le (single_le_sum (f:=F d) (fun t _ => p.blue.nn d t) hc)
  rw [p.blue.cross,rv.val,ite_eq_right (fun h => hdu (p.symm h)),
    ite_eq_right (fun h => hd d rd.flip.pos hdv (p.symm h))] at hc'
  omega

lemma no_light (u : X) : F u u ≠ 1 := by
  intro hu
  have hs := p.light_must_loop hu
  have hm := p.loop_two (show 0 < F u u by omega)
  have h (x : X) (hx : x ∈ C u) : cap F H x x = (if x=u then (1:ℤ) else 0) := by
    rw [p.common_diag]
    split
    · subst x;exact hu
    rename_i hn
    have := p.blue.nn x x
    have := p.blue.upper x x
    have h₀ : x ∉ C x := fun he => hn (p.independent hm hs he hx).symm
    have := mt (p.light_must_loop (u:=x)) h₀
    have := mt (p.fixed_loop (s:=x)) h₀
    omega
  obtain ⟨m,hp⟩ := off_sum (cap F H) p.common_sym (C u)
  change inner C F H u = _ at hp
  rw [p.inner_two hm,hu,sum_congr rfl h,sum_ite_eq',ite_eq_left hs] at hp
  obtain ⟨a,ha⟩ := p.even
  omega

end Trio
end Twin

end
end HMY
