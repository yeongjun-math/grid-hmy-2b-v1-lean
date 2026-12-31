module

public import HMY.AbsMatching
public import HMY.Restore
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

lemma Plain.relink (g : Plain G) (hne : x ≠ y) : Plain (HMY.relink G x y) := by
  refine ⟨sym_of_mem ?_,?_⟩
  · intro i j h
    rw [mem_relink] at h ⊢
    exact h.imp (fun he => g.flip he)
      (fun u => u.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm))
  · intro i h
    rw [mem_relink] at h
    exact h.elim (g.diag i) (fun u => u.elim (fun e => hne (e.1.symm.trans e.2))
      (fun e => hne (e.2.symm.trans e.1)))

lemma Plain.relink_count (a : Plain A) (hne : x ≠ y) (hn : y ∉ A x) :
    marks (HMY.relink A x y) = marks A + 2 := by
  have he : sheet (HMY.relink A x y) \ sheet A = {(x,y),(y,x)} := by
    ext ⟨i,j⟩
    have hx : x ∉ A y := fun h => hn (a.flip h)
    simp only [mem_sdiff,mem_sheet,mem_relink,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  have ht := marks_diff (HMY.relink A x y) A
  rw [loss_enlarge (relink_en _ _ _),loss,he,card_insert_of_notMem (by simp [hne]),
    card_singleton] at ht
  omega

lemma MatchOn.fixed {S : Finset X} (a : MatchOn H G S) (hi : i ∉ S) : H i = G i := by
  apply Subset.antisymm _ (a.en _)
  intro j hj
  by_contra hn
  exact hi (a.ends _ _ hj hn).1

lemma match_step {S T : Finset X} (a : MatchOn H G T) (ht : T ⊆ S)
    (hx : x ∈ S) (hy : y ∈ S) (hnx : x ∉ T) (hny : y ∉ T) (hne : x ≠ y) :
    MatchOn (relink H x y) G S := by
  refine ⟨a.en.trans (relink_en _ _ _),?_,?_⟩
  · intro i j h hn
    rcases mem_relink.mp h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ht (a.ends _ _ h hn).1,ht (a.ends _ _ h hn).2⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  · intro i
    by_cases hi : i=x
    · subst i
      have hs : relink H x y x \ G x ⊆ {y} := by
        intro j hj
        obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
        simp [a.fixed hnx,hne,hn] at hj
        exact mem_singleton.mpr hj
      simpa using card_le_card hs
    by_cases hj : i=y
    · subst i
      have hs : relink H x y y \ G y ⊆ {x} := by
        intro j hj
        obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
        simp [a.fixed hny,hi,hn] at hj
        exact mem_singleton.mpr hj
      simpa using card_le_card hs
    have he : relink H x y i = H i := by ext; simp [hi,hj]
    rw [he]
    exact a.once i

lemma build_matching (g : Plain G) {S : Finset X}
    (hind : ∀ x ∈ S, ∀ y ∈ G x, y ∉ S) {t : ℕ} (ht : 2*t ≤ #S) :
    ∃ H, Plain H ∧ MatchOn H G S ∧ marks H = marks G + 2*(t:ℤ) := by
  induction t generalizing S with
  | zero =>
    refine ⟨G,g,⟨fun _ => Subset.refl _,fun _ _ h hn => (hn h).elim,?_⟩,by simp⟩
    simp
  | succ t ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #S)
    have h1 := card_erase_add_one hx
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < #(S.erase x))
    have h2 := card_erase_add_one hy
    let T := (S.erase x).erase y
    have hs : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hx' : x ∉ T := fun h => notMem_erase _ _ (mem_erase.mp h).2
    have hy' : y ∉ T := notMem_erase _ _
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    have he : 2*t ≤ #T := by unfold T; omega
    obtain ⟨H,h,a,hh⟩ := ih (fun i hi j hj hj' => hind i (hs hi) j hj (hs hj')) he
    refine ⟨_,h.relink hn.symm,match_step a hs hx hy hx' hy' hn.symm,?_⟩
    have hl : y ∉ H x := by rw [a.fixed hx']; exact fun e => hind x hx y e hy
    rw [h.relink_count hn.symm hl,hh]
    omega

lemma plane_matching (p : PlaneData q Q B) {t : ℕ} (ht : 2*(t:ℤ) ≤ q+1) :
    ∃ H : Board X X, Plain H ∧ marks H = marks Q + 2*(t:ℤ) ∧ (copies H:ℤ) = (t:ℤ)*(q-1) := by
  have he : 2*t ≤ #(loops B) := by have := p.absolute_lower; omega
  obtain ⟨H,h,m,hc⟩ := build_matching p.l.simple.plain (fun _ hx _ hy =>
    p.l.none_absolute hx hy) he
  exact ⟨H,h,hc,count_abs_matching p h (by omega) m⟩


end
end HMY
