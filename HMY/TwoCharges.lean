module

public import HMY.PolarPaths

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q : Board X X} {i j k l : X}

def paidEdges (H : Board X X) (i j : X) (M : Finset (X × X)) :=
  M.biUnion fun p => trail i j p \ sheet H

lemma paid_sub (g : Simple Q) {M : Finset (X × X)} (hs : M ⊆ chainSet Q i j) :
    paidEdges H i j M ⊆ sheet Q \ sheet H := by
  intro z hz
  obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
  exact mem_sdiff.mpr ⟨chain_edge g.plain (hs hp) (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩

lemma many_paid (g : Simple Q) (h : Simple H) (hj : j ∈ H i) (hn : j ∉ Q i)
    {M : Finset (X × X)} (hs : M ⊆ chainSet Q i j) :
    2*(#M:ℤ) ≤ (#(paidEdges H i j M):ℤ) := by
  let D := fun p => trail i j p \ sheet H
  have hd : (↑M : Set (X × X)).PairwiseDisjoint D := by
    intro p hp t ht e
    exact Disjoint.mono sdiff_subset sdiff_subset
      (chain_unique g (h.ne hj).symm hn (hs hp) (hs ht) e)
  have hl (p : X × X) (hp : p ∈ M) : 2 ≤ (#(D p):ℤ) := by
    apply chain_lost g h.plain (hs hp)
    intro he
    obtain ⟨hx,hy,hz⟩ := mem_chain.mp he
    have hv : p.1 ≠ j := fun e => hn (e ▸ (mem_chain.mp (hs hp)).1)
    have hu : p.2 ≠ i := fun e => hn (g.flip (e ▸ (mem_chain.mp (hs hp)).2.1))
    exact hu (h.free.rect hv hz (h.flip hx) hy (h.flip hj))
  change 2*(#M:ℤ) ≤ (#(M.biUnion D):ℤ)
  rw [card_biUnion hd,Nat.cast_sum,mul_comm]
  exact isum_lo hl

lemma charge_double (g : Simple Q) (h : Simple H) (hj : j ∈ H i) (hn : j ∉ Q i) :
    2*paths Q i j ≤ loss Q H := by
  rw [← chain_card g.plain]
  have hs : chainSet Q i j ⊆ chainSet Q i j := Subset.refl _
  exact (many_paid g h hj hn hs).trans (Int.ofNat_le.mpr (card_le_card (paid_sub g hs)))

lemma Polar.max_deg (p : Polar q Q) (i : X) : (#(Q i):ℤ) ≤ q+1 := by
  obtain ⟨B,l,hr⟩ := p.matrix
  have := card_le_card (l.en i)
  have := hr.1 i
  unfold f at this
  omega

def spared (Q H : Board X X) (i j k l : X) : Finset (X × X) :=
  (chainSet Q i j).filter fun p => p.1 ∈ H i ∧ p.2 ∉ reach Q (fun _ => l) k

lemma relevant (g : Simple Q) (hjk : j ≠ k) (hjl : j ≠ l) :
    #(Q j ∩ reach Q (fun _ => l) k) ≤ 4 := by
  have he : (#(Q j ∩ (near Q k ∪ near Q l)):ℤ) ≤
      (#(near Q k ∩ Q j):ℤ) + #(near Q l ∩ Q j) := by
    apply cover_card
    intro x hx
    obtain ⟨hj,ha⟩ := mem_inter.mp hx
    exact (mem_union.mp ha).imp (fun h => mem_inter.mpr ⟨h,hj⟩)
      (fun h => mem_inter.mpr ⟨h,hj⟩)
  have := clip_card k Q (Q j)
  have := clip_card l Q (Q j)
  have := g.free k j hjk.symm
  have := g.free l j hjl.symm
  change #(Q j ∩ (near Q k ∪ near Q l)) ≤ 4
  omega

lemma spared_size (p : Polar q Q) (hij : i ≠ j) (hn : j ∉ Q i)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    (#(commonBoard H Q i):ℤ) - 6 ≤ (#(spared Q H i j k l):ℤ) := by
  let M := chainSet Q i j
  let D := M.filter (fun p => p.1 ∉ H i)
  let E := M.filter (fun p => p.2 ∈ reach Q (fun _ => l) k)
  have hD : #D ≤ #(Q i \ H i) := by
    apply card_via (z := Prod.fst)
    · intro x hx y hy he
      obtain ⟨a,b,c⟩ := mem_chain.mp (mem_filter.mp hx).1
      obtain ⟨_,d,e⟩ := mem_chain.mp (mem_filter.mp hy).1
      change x.1 = y.1 at he
      rw [← he] at e
      have hu : x.1 ≠ j := by intro h; exact hn (h ▸ a)
      exact Prod.ext he (p.simple.free.rect hu c e b d)
    · intro x hx
      exact mem_sdiff.mpr ⟨(mem_chain.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have hE : #E ≤ #(Q j ∩ reach Q (fun _ => l) k) := by
    apply card_via (z := Prod.snd)
    · intro x hx y hy he
      obtain ⟨a,b,c⟩ := mem_chain.mp (mem_filter.mp hx).1
      obtain ⟨d,_,e⟩ := mem_chain.mp (mem_filter.mp hy).1
      change x.2 = y.2 at he
      rw [← he] at e
      have hu : x.2 ≠ i := by intro h; exact hn (p.simple.flip (h ▸ b))
      exact Prod.ext (p.simple.free.rect hu (p.simple.flip c) (p.simple.flip e) a d) he
    · intro x hx
      exact mem_inter.mpr ⟨(mem_chain.mp (mem_filter.mp hx).1).2.1,(mem_filter.mp hx).2⟩
  have hv : (#M:ℤ) ≤ (#(spared Q H i j k l):ℤ) + #(D ∪ E) := by
    apply cover_card
    intro z hz
    by_cases he : z.1 ∈ H i
    · by_cases ht : z.2 ∈ reach Q (fun _ => l) k
      · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hz,ht⟩))
      · exact Or.inl (mem_filter.mpr ⟨hz,he,ht⟩)
    · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨hz,he⟩))
  have := card_union_le D E
  have := relevant p.simple hjk hjl
  have := p.max_deg i
  have := p.rich hij hn
  have hcard : (#M:ℤ) = paths Q i j := chain_card p.simple.plain i j
  have ht := int_sub_card (Q i) (H i)
  rw [inter_comm] at ht
  unfold commonBoard
  omega

end
end HMY
