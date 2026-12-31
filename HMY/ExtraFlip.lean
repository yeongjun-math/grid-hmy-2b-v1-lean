module

public import HMY.EvenResidual

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace OneExtra
variable (p : OneExtra q B) {i j x y z : X}

def twist (B : Board X X) : Board X X := fun i => (miss B i).biUnion B

include p

lemma row (hx : x ∈ miss B i) : twist B i = B x := by
  simp [twist,p.single_of hx]

lemma get (i : X) : ∃ x, x ∈ miss B i := card_pos.mp (by rw [p.single]; decide)

lemma symmetric : dual (twist B) = twist B := by
  apply sym_of_mem
  intro i j hij
  obtain ⟨x,hx⟩ := p.get i
  obtain ⟨y,hy⟩ := p.get j
  rw [p.row hx]
  rw [p.row hy] at hij
  exact (symm_mem p.sym).mp (p.opposite (miss_comm.mp hy) hx hij)

lemma flipped : OneExtra q (twist B) := by
  have ht (i : X) : f q (twist B) i = 0 := by
    obtain ⟨x,hx⟩ := p.get i
    rw [f,p.row hx]
    exact p.reg.1 x
  refine ⟨p.even,p.size,?_,p.symmetric,ht,by rw [p.symmetric];exact ht⟩
  intro i j hij
  obtain ⟨x,hx⟩ := p.get i
  obtain ⟨y,hy⟩ := p.get j
  rw [p.row hx,p.row hy]
  apply p.free
  rintro rfl
  have e := miss_comm.mp hy
  rw [p.single_of (miss_comm.mp hx)] at e
  exact hij (mem_singleton.mp e).symm

lemma twice : twist (twist B) = B := by
  funext i
  obtain ⟨x,hx⟩ := p.get i
  have hh : x ∈ miss (twist B) i := by
    rw [mem_miss,p.row hx,p.row (miss_comm.mp hx)]
    exact ⟨(mem_miss.mp hx).1,(mem_miss.mp (miss_comm.mp hx)).2⟩
  rw [p.flipped.row hh,p.row (miss_comm.mp hx)]

lemma zeros : unseen B ⊆ loops (twist B) := by
  intro i hi
  obtain ⟨x,hx,hxi⟩ := p.partner hi
  rw [mem_loops,p.row hx]
  exact (symm_mem p.sym).mp hxi

lemma partner_loop (hx : x ∈ miss B i) (hi : i ∈ loops B) : x ∈ loops B :=
  mem_loops.mpr (p.opposite hx hx (mem_loops.mp hi))


lemma paired : ∃ m : ℤ, (#(loops B):ℤ) = 2*m := by
  let D : Board X X := fun i => if i ∈ loops B then miss B i else ∅
  have hs : dual D = D := by
    apply sym_of_mem
    intro i j h
    unfold D at *
    split at h
    next hj => rw [ite_eq_left (p.partner_loop h hj)]; exact miss_comm.mp h
    next => exact (notMem_empty i h).elim
  have hn (i : X) : i ∉ D i := by unfold D; split <;> simp
  have hc (i : X) : (#(univ ∩ D i):ℤ) = if i ∈ loops B then (1:ℤ) else 0 := by
    rw [univ_inter]
    unfold D
    split <;> simp [p.single]
  obtain ⟨m,hm⟩ := degree_even_on hs univ (fun i _ => hn i)
  simp_rw [hc] at hm
  rw [sum_boole,filter_mem_eq_inter,univ_inter] at hm
  exact ⟨m,hm⟩

lemma half (z : X) : 2*(loopNbr B z:ℤ) ≤ #(loops B) := by
  choose τ hτ using p.get
  have inj : Function.Injective τ := by
    intro i j e
    have ht := miss_comm.mp (hτ i)
    rw [e,p.single_of (miss_comm.mp (hτ j))] at ht
    exact mem_singleton.mp ht
  have ht : #(loops B ∩ B z) ≤ #(loops B \ B z) := by
    apply card_le_card_of_injOn τ _ inj.injOn
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    refine mem_sdiff.mpr ⟨p.partner_loop (hτ i) h₁,fun h => ?_⟩
    exact not_missed ((symm_mem p.sym).mp h₂) ((symm_mem p.sym).mp h) (hτ i)
  have := card_sdiff_add_card_inter (loops B) (B z)
  unfold loopNbr
  omega

end OneExtra

end
end HMY
