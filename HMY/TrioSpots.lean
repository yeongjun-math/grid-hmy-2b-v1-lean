module

public import HMY.TrioQuartet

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


omit p in
lemma off_sum (W : Wt X) (hs : ∀ i j, W i j = W j i) (S : Finset X) :
    ∃ m : ℤ, (∑ i ∈ S, ∑ j ∈ S, W i j) = (∑ i ∈ S, W i i) + 2*m := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + ∑ j ∈ S, W i j,?_⟩
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib,hm]
    simp_rw [hs _ i]
    ring

lemma saw_odd (h : same F H i = 2) :
    ∃ m : ℤ, (#(loops C ∩ C i):ℤ) = 2*m + 1 := by
  let W : Wt X := fun x y => if y ∈ C x then 1 else 0
  have hw (x y : X) : W x y = W y x := by simp only [W,p.adj (i:=y) (j:=x)]
  obtain ⟨m,hm⟩ := off_sum W hw (C i)
  have hd : (∑ x ∈ C i, W x x) = (#(loops C ∩ C i):ℤ) := by
    rw [card_inter_sum]
    simp only [W,mem_loops]
  have hv (x : X) : (∑ y ∈ C i, W x y) = (if x=i then q else 0) + 1 := by
    unfold W
    rw [← card_inter_sum,inter_comm,p.co,(p.match_iff _).mp h x]
    ring
  simp_rw [hv] at hm
  rw [hd,sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,p.deg] at hm
  obtain ⟨u,hu⟩ := p.even
  by_cases he : i ∈ C i
  · rw [ite_eq_left he] at hm
    exact ⟨q-m,by omega⟩
  rw [ite_eq_right he] at hm
  exact ⟨u-m,by omega⟩

lemma saw (hi : same F H i = 2) : ∃ x ∈ loops C, x ∈ C i := by
  obtain ⟨m,hm⟩ := p.saw_odd hi
  have hc : 0 < #(loops C ∩ C i) := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact ⟨x,mem_inter.mp hx⟩

lemma hits (hi : i ∉ C i) (S : Finset X) (h : ∀ j ∈ S, same F H j = 2) :
    #(S ∩ C i) ≤ 9 := by
  let U := fun x => C x ∩ C i
  have hu : S ∩ C i ⊆ (loops C).biUnion U := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_inter.mp hj
    obtain ⟨x,hx,he⟩ := p.saw (h _ ha)
    exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨p.symm he,hb⟩⟩
  have h₁ := union_bound (U:=U) (S:=loops C) (m:=3) (by
    intro x hx
    exact p.code_le (fun e => hi (e ▸ mem_loops.mp hx)))
  have := card_le_card hu
  have := p.fewLoops
  omega

lemma independent (h : same F H i = 2) (hi : i ∈ C i) (hj : j ∈ C j)
    (hx : j ∈ C i) : i = j := by
  by_contra hn
  obtain ⟨z,_,_,hz⟩ := p.witness hn ((p.match_iff _).mp h j)
  exact hn ((hz i hi (p.symm hx)).trans (hz j hx hj).symm)

lemma fixed_all (hs : F s s = 2) (hi : i ∈ C s) : same F H i = 2 := by
  have he := p.blue.full hs
  have hp := p.blue.sees (p.symm hi) s
  rw [he.two] at hp
  have hh (t : X) : F i t ≤ H i t := by
    by_contra! hm
    have hn := p.red.nn i t
    have ht := p.blue.sees_all hp (show 0 < F i t by omega)
    exact p.exclude hm (p.symm hi) (p.symm ht)
  unfold same cap
  simp_rw [min_eq_left (hh _)]
  exact p.blue.total _

lemma fixed_loop (hs : F s s = 2) : s ∈ C s := by
  by_contra hn
  have := p.hits hn (C s) (fun _ => p.fixed_all hs)
  rw [inter_self] at this
  have := p.deg s
  have := p.large
  omega


lemma fixed_unique (hi : F i i = 2) (hj : F j j = 2) : i = j := by
  by_contra hn
  have h := p.fixed_all hi (p.fixed_loop hi)
  obtain ⟨x,hx,hy,hz⟩ := p.witness hn ((p.match_iff _).mp h j)
  have fx := p.blue.force (v:=x) hz
    (by rw [(p.blue.full hi).val,ite_eq_left (p.symm hx)];norm_num)
    (by rw [(p.blue.full hj).val,ite_eq_left (p.symm hy)];norm_num)
  have hx' := p.fixed_loop fx
  have he := p.independent h (p.fixed_loop hi) hx' hx
  have hf := p.independent (p.fixed_all hj (p.fixed_loop hj)) (p.fixed_loop hj) hx' hy
  exact hn (he.trans hf.symm)

lemma twin_centre (hn : v ≠ w) (f : F v w = 2) (g : H v w = 2) :
    ∃ x, F x x = 2 := by
  obtain ⟨x,hv,hw,hx⟩ := p.witness hn (f.trans g.symm)
  refine ⟨x,p.blue.force hx ?_ ?_⟩
  · rw [(p.blue.full f).val,ite_eq_left (p.symm hw)];norm_num
  · rw [(p.blue.full ((p.blue.sym w v).trans f)).val,ite_eq_left (p.symm hv)];norm_num

end Trio
end Twin

end
end HMY
