module

public import HMY.TwoCharges
public import HMY.Recovery
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q : Board X X} {i j k l : X}

lemma separate_paid (h : Simple H) :
    Disjoint (paidEdges H i j (spared Q H i j k l)) (paidEdges H k l (chainSet Q k l)) := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ h₁ h₂
  obtain ⟨p,hp,hd⟩ := mem_biUnion.mp h₁
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp h₂
  obtain ⟨_,hi,hv⟩ := mem_filter.mp hp
  obtain ⟨hk,hl,_⟩ := mem_chain.mp ht
  have hb : (a,b) ∈ trail k l t := (mem_sdiff.mp ht').1
  have ha : (a,b) ∈ trail i j p := (mem_sdiff.mp hd).1
  have hn : (a,b) ∉ sheet H := (mem_sdiff.mp hd).2
  have hm : p.2 = a ∨ p.2 = b := by
    have h3 : (a,b) ≠ (i,p.1) := fun e => hn (e.symm ▸ mem_sheet.mpr hi)
    have h4 : (a,b) ≠ (p.1,i) := fun e => hn (e.symm ▸ mem_sheet.mpr (h.flip hi))
    simp only [trail,mem_insert,mem_singleton] at ha
    grind
  have hx : p.2 ≠ k := fun e => hv (mem_union_left _ (mem_insert.mpr (Or.inl e)))
  have hy : p.2 ≠ l := fun e => hv (mem_union_right _ (mem_insert.mpr (Or.inl e)))
  have hu : p.2 ≠ t.1 := fun e => hv (mem_union_left _ (mem_insert_of_mem (e.symm ▸ hk)))
  have hz : p.2 ≠ t.2 := fun e => hv (mem_union_right _ (mem_insert_of_mem (e.symm ▸ hl)))
  simp only [trail,mem_insert,mem_singleton] at hb
  grind only

/-- Two distinct non-host edges force additional losses over a single charge.
Only one endpoint of the first edge needs to avoid the other edge. -/
lemma separated_price (p : Polar q Q) (h : Simple H)
    (hj : j ∈ H i) (hn : j ∉ Q i) (hl : l ∈ H k) (hv : l ∉ Q k)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    2*(q-1) + 2*((#(commonBoard H Q i):ℤ)-6) ≤ loss Q H := by
  let M := spared Q H i j k l
  let L := chainSet Q k l
  have ms : M ⊆ chainSet Q i j := filter_subset _ _
  have ls : L ⊆ chainSet Q k l := Subset.refl _
  have hu : paidEdges H i j M ∪ paidEdges H k l L ⊆ sheet Q \ sheet H :=
    union_subset (paid_sub p.simple ms) (paid_sub p.simple ls)
  have hh := card_le_card hu
  rw [card_union_of_disjoint (separate_paid h)] at hh
  change #(paidEdges H i j M) + #(paidEdges H k l L) ≤ #(sheet Q \ sheet H) at hh
  have hm := many_paid p.simple h hj hn ms
  have he := many_paid p.simple h hl hv ls
  have hz := p.rich (h.ne hl).symm hv
  have hs := spared_size (H:=H) p (h.ne hj).symm hn hjk hjl
  have ht : (#L:ℤ) = paths Q k l := chain_card p.simple.plain k l
  change (#(commonBoard H Q i):ℤ) - 6 ≤ (#M:ℤ) at hs
  unfold loss
  omega

lemma private_loss (H Q : Board X X) (i : X) :
    (#(H i):ℤ) ≤ (#(commonBoard H Q i):ℤ) + loss H Q := by
  have := deg_loss (show Enlarge (commonBoard H Q) H from fun _ => inter_subset_left) i
  rwa [common_loss] at this

lemma high_recover (p : Polar q Q) (h : Simple H) (hq : 1000 ≤ q)
    (dm : ∀ x, q < 5*(#(H x):ℤ)) (hl : 50*loss H Q ≤ q)
    (he : marks Q - 2*q + 6 ≤ marks H) : Enlarge H Q := by
  intro k l ha
  by_contra hb
  have ht := marks_diff H Q
  have h1 := p.rich (h.ne ha).symm hb
  have h2 := charge_double p.simple h ha hb
  have cover (i j : X) (hj : j ∈ H i) (hn : j ∉ Q i) : j = k ∨ j = l := by
    by_contra hh
    obtain ⟨hk,hl'⟩ := not_or.mp hh
    have hc := separated_price p h hj hn ha hb hk hl'
    have := private_loss H Q i
    have := dm i
    omega
  have hs : sheet H \ sheet Q ⊆ {(k,l),(l,k)} := by
    rintro ⟨i,j⟩ hx
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hx
    have h' : j ∈ H i := mem_sheet.mp hj
    have hn' : j ∉ Q i := fun e => hn (mem_sheet.mpr e)
    have := cover i j h' hn'
    have := cover j i (h.flip h') (fun e => hn' (p.simple.flip e))
    have := h.ne h'
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  have := card_le_card hs
  have := card_insert_le (k,l) {(l,k)}
  rw [card_singleton] at this
  unfold loss at *
  omega

lemma Polar.recover_sharp (p : Polar q Q) (h : Simple H)
    (hl : loss Q H < 2*(q-1)) : Enlarge H Q := by
  intro i j hj
  by_contra hn
  have := p.rich (h.ne hj).symm hn
  have := charge_double p.simple h hj hn
  omega

end
end HMY
