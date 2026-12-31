module

public import HMY.Stability

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma mute_mono (en : Enlarge A B) (w : X) : Enlarge (mute A w) (mute B w) := by
  intro i x hx
  obtain ⟨h,ht⟩ := mem_mute.mp hx
  exact mem_mute.mpr ⟨en i h,ht⟩

lemma merge_r {M Q : Board X X} {w i p : X} (g : Simple M) (P : AwayPlane q w Q)
    (en : Enlarge M Q) (hi : i ≠ w) (hp : p ≠ w) (hn : i ≠ p) (hni : p ∉ Q i) :
    r M p i ≤ 2 + (marks Q - marks M) := by
  have hh := P.rich hi hp hn hni
  have ht := path_decrease en P.simple.free hni
  have ha := P.maxdeg i hi
  have := card_le_card (en i)
  have hni' : i ∉ M p := fun e => hni (en _ (g.flip e))
  rw [sym_paths g.sym,paths_eq g.free hni',g.sym] at ht
  omega

lemma recover_using {M Q : Board X X} {S : Finset X} {i w u p : X}
    (g : Simple G) (m : Simple M)
    (en : Enlarge M Q)
    (old : mute M i = core G i w) (hu : u = i ∨ u = w)
    (hs : S ⊆ G u) (hM : S ⊆ M i)
    (hcost : p ∉ Q i → r M p i < (#S : ℤ))
    (hp : p ∈ G u) (hpi : p ≠ i) (_hpw : p ≠ w) : p ∈ Q i := by
  by_contra hn
  have hm : p ∉ M i := fun h => hn (en _ h)
  have ht : S ⊆ miss M p ∩ M i := by
    intro x hx
    have hxi := m.ne (hM hx)
    have hxp : x ≠ p := fun h => hm (h ▸ hM hx)
    refine mem_inter.mpr ⟨mem_miss.mpr ⟨hxp,?_⟩,hM hx⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hpz,hxz⟩ := mem_inter.mp hz
    have hzi : z ≠ i := fun h => hm (m.flip (h ▸ hpz))
    have h₁ : z ∈ core G i w p := old ▸ mem_mute.mpr ⟨hpz,hpi,hzi⟩
    have h₂ : z ∈ core G i w x := old ▸ mem_mute.mpr ⟨hxz,hxi,hzi⟩
    have hz' : z = u := g.free.rect hxp (core_en _ _ _ _ h₂)
      (g.flip (hs hx)) (core_en _ _ _ _ h₁) (g.flip hp)
    have hzw := (mem_mute.mp (mem_mute.mp h₁).1).2.2
    rcases hu with hu|hu
    · exact hzi (hz'.trans hu)
    · exact hzw (hz'.trans hu)
  have he := hcost hn
  rw [sym_r m.sym] at he
  have := card_le_card ht
  omega

lemma recover_side {M Q : Board X X} {S : Finset X} {i w u p : X}
    (g : Simple G) (m : Simple M) (P : AwayPlane q w Q)
    (en : Enlarge M Q) (hi : i ≠ w)
    (old : mute M i = core G i w) (hu : u = i ∨ u = w)
    (hs : S ⊆ G u) (hM : S ⊆ M i)
    (hcost : 2 + (marks Q - marks M) < (#S : ℤ))
    (hp : p ∈ G u) (hpi : p ≠ i) (hpw : p ≠ w) : p ∈ Q i := by
  apply recover_using g m en old hu hs hM _ hp hpi hpw
  intro hn
  exact (merge_r m P en hi hpw hpi.symm hn).trans_lt hcost

lemma external_count (g : Simple G) {i w : X} (hn : i ≠ w) (Q : Board X X)
    (h₁ : (G i).erase w ⊆ Q i) (h₂ : (G w).erase i ⊆ Q i) :
    marks G ≤ marks (core G i w) + 2*(#(Q i) : ℤ) + 4 := by
  have he : marks (core G i w) = marks G - 2*(#(G w) : ℤ) - 2*(#((G i).erase w) : ℤ) := by
    rw [core,mute_count (g.muted w),mute_count g,mute_ne _ hn]
  have hu := two_in h₁ h₂
  have hm := card_le_card (inter_subset_inter (erase_subset w (G i)) (erase_subset i (G w)))
  have ht := g.free i w hn
  have hc : #(G w) ≤ #((G w).erase i)+1 := by
    by_cases h : i ∈ G w
    · exact (card_erase_add_one h).symm.le
    · simp [h]
  omega

lemma split_cap (g : Simple G) (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1+1)
    (hm : target q ≤ marks G) (dm : ∀ i, q < 10*(#(G i) : ℤ))
    {i w : X} {S T : Finset X} (a : SplitSets q G i w S T) :
    marks G ≤ target q + 4 := by
  let M := merge G i w S T
  have m : Simple M := a.simple g
  have hq := r.large.base
  have hcost : 1000 * (marks G - marks M) ≤ q := a.near_marks g (by omega)
  obtain ⟨Q,p,en⟩ := lift_stability m r sz (w := w) (a.isolated g) (by omega)
  have h1 := a.costL
  have h2 := a.costR
  have h3 := dm i
  have h4 := dm w
  have hc := p.cap
  have old : mute M i = core G i w := a.old g
  have ht : M i = S ∪ T := star_new (core_i _ _ _)
  have hs : (G i).erase w ⊆ Q i := by
    intro z hz
    obtain ⟨hzw,hz⟩ := mem_erase.mp hz
    exact recover_side g m p en a.ne old (Or.inl rfl) a.left
      (by rw [ht]; exact subset_union_left) (by omega) hz (g.ne hz) hzw
  have hu : (G w).erase i ⊆ Q i := by
    intro z hz
    obtain ⟨hzi,hz⟩ := mem_erase.mp hz
    exact recover_side g m p en a.ne old (Or.inr rfl) a.right
      (by rw [ht]; exact subset_union_right) (by omega) hz hzi (g.ne hz)
  have hh := external_count g a.ne Q hs hu
  have hb := marks_mono (mute_mono en i)
  rw [old,mute_count p.simple] at hb
  omega


end
end HMY
