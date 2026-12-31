module

public import HMY.TwinSelect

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

def tri (D : Wt X) (a : X) := insert a (univ.filter (fun t => 0 < D a t))

/-- Exclude witnesses of a pair in one closed two-factor neighbourhood. -/
def ban (C : Board X X) (D : Wt X) (i : X) := (C i).biUnion fun a =>
  (tri D a).biUnion fun b => (tri D a).biUnion fun c => if b=c then ∅ else C b ∩ C c

lemma Layer.tri_le (d : Layer C D) (a : X) : (#(tri D a):ℤ) ≤ 3 := by
  have h := d.reach_le {a}
  simp only [reach,singleton_biUnion,card_singleton] at h
  unfold tri
  have := card_insert_le a (univ.filter (fun t => 0 < D a t))
  omega

lemma union_bound {S : Finset X} {U : X → Finset Y} {m : ℤ}
    (h : ∀ x ∈ S, (#(U x):ℤ) ≤ m) : (#(S.biUnion U):ℤ) ≤ (#S:ℤ)*m := by
  have hh : (#(S.biUnion U):ℤ) ≤ ∑ i ∈ S, (#(U i):ℤ) := by
    exact_mod_cast (card_biUnion_le (s := S) (t := U))
  exact hh.trans (isum_hi h)

namespace Duo
variable (p : Duo q C s F H)
include p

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

end Duo
end Twin

end
end HMY
