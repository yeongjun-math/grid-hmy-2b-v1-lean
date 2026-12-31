module

public import HMY.SharpStep
public import HMY.Nucleus
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {Q : Board X X} {T : Finset X} {s : ℤ} {x y z : X}

namespace SharpStep
variable (d : SharpStep Q A T s)
include d

lemma dominant (hy : y ∈ removed Q A x) :
    touch A T x + touch A T y = s ∧ (Q x ∩ Q y).Nonempty ∧
      ∀ i ∈ T, i=x ∨ i=y ∨ i ∈ Q x ∨ i ∈ Q y := by
  obtain ⟨hx,ht⟩ := d.endpoints hy
  have ny := (mem_removed.mp hy).2
  have hne := (removed_simple d.u.g d.u.a).ne hy
  let U := (A x ∩ T) ∪ (A y ∩ T)
  let V := (T.erase x).erase y
  have hs : U ⊆ V := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨fun e => ny (e ▸ h₁),mem_erase.mpr ⟨d.u.a.ne h₁,h₂⟩⟩
    · obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨d.u.a.ne h₁,
        mem_erase.mpr ⟨fun e => ny (d.u.a.flip (e ▸ h₁)),h₂⟩⟩
  have hv : (#V:ℤ)=s-1 := by
    have := d.single_size hy
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hne,ht⟩)
    unfold V
    omega
  have hn := card_le_card hs
  have hm : #U + #(A x ∩ T ∩ (A y ∩ T)) = #(A x ∩ T) + #(A y ∩ T) :=
    card_union_add_card_inter _ _
  have hc := (card_le_card (inter_subset_inter (show A x ∩ T ⊆ A x from inter_subset_left)
    (show A y ∩ T ⊆ A y from inter_subset_left))).trans (d.u.a.free x y hne.symm)
  have hi := d.high x y hy
  unfold touch at *
  refine ⟨by omega,?_,?_⟩
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #(A x ∩ T ∩ (A y ∩ T)) by omega)
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
    exact ⟨u,mem_inter.mpr ⟨d.u.en _ (mem_inter.mp h₁).1,d.u.en _ (mem_inter.mp h₂).1⟩⟩
  · intro i hi
    have hu : U=V := eq_of_subset_of_card_le hs (by omega)
    by_cases h : i=x
    · exact Or.inl h
    right
    by_cases h' : i=y
    · exact Or.inl h'
    have hi' : i ∈ V := mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,hi⟩⟩
    rw [← hu] at hi'
    exact Or.inr ((mem_union.mp hi').imp (fun e => d.u.en _ (mem_inter.mp e).1)
      (fun e => d.u.en _ (mem_inter.mp e).1))

lemma impossible_one (p : PlaneData q Q B) (hz : Q z = loops B)
    (hy : y ∈ removed Q A x) : False := by
  have l := p.l
  have g := l.simple
  obtain ⟨hs,⟨v,hv⟩,dom⟩ := d.dominant hy
  obtain ⟨hx,ht⟩ := d.endpoints hy
  have hxy := (mem_removed.mp hy).1
  have h₁ := (mem_inter.mp hv).1
  have h₂ := (mem_inter.mp hv).2
  have nx : x ∉ loops B := fun h => l.no_triangle h hxy h₁ h₂
  have ny : y ∉ loops B := fun h => l.no_triangle h (g.flip hxy) h₂ h₁
  have hn : z ∉ T := by
    intro h
    rw [← hz] at nx ny
    rcases dom _ h with he|he|he|he
    · subst z; exact ny hxy
    · subst z; exact nx (g.flip hxy)
    · exact nx (g.flip he)
    · exact ny (g.flip he)
  have hbound := broken_tree l hz hn hx ht hxy v hv
  have hc := relink_value d.u.a (g.ne hxy).symm (mem_removed.mp hy).2 hx ht
  rw [d.sole hy,p.toll_graph,hs] at hc
  have hsize := d.single_size hy
  have hb := d.bad
  unfold pairs at hc hb
  nlinarith

lemma impossible (p : PlaneData q Q B) (hz : Q z = loops B) : False := by
  by_cases he : ∀ x, Q x ⊆ A x
  · have hQA : Q = A := funext (fun x => Subset.antisymm (he x) (d.u.en x))
    subst A
    have ht : (#T:ℤ)=s := by have := d.u.balance; omega
    have := d.large
    have hh := tree_estimate p.l hz (show T.Nonempty from card_pos.mp (by omega))
    have hb := d.bad
    rw [p.toll_graph,ht] at hb
    unfold pairs at hb
    nlinarith
  push Not at he
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy,hn⟩ := not_subset.mp hx
  exact d.impossible_one p hz (mem_removed.mpr ⟨hy,hn⟩)
end SharpStep

theorem sharp_attachment (p : PlaneData q Q B) (h : marks Q = target q)
    (u : Attachment Q A T s) (hs : 2 ≤ s) :
    pairs (s-1) ≤ toll A T := by
  obtain ⟨z,hz⟩ := p.nucleus h
  rw [← one_mul (toll A T)]
  apply attachment_induction (c:=1) (k:=2) (F:=fun t => pairs (t-1)) (by decide)
    (fun t h => pairs_mono (by omega) (by omega)) _ u hs
  intro A' U t a ht hi step
  rw [one_mul]
  by_contra! hh
  have hl : 3 ≤ t := by
    by_contra! hn
    rw [show t=2 by omega,show pairs (2-1) = 0 from rfl] at hh
    exact (toll_nn _ _).not_gt hh
  have hm (i j : X) (hj : j ∈ removed Q A' i) : t ≤ touch A' U i + touch A' U j := by
    obtain ⟨h₁,h₂⟩ := mem_removed.mp hj
    have he := step i j h₁ h₂
    unfold pairs at he
    ring_nf at he
    omega
  exact SharpStep.impossible ⟨a,hl,hi,hm,hh⟩ p hz


end
end HMY
