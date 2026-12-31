module

public import HMY.Star
public import HMY.Ramsey
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def near (G : Board X X) (i : X) := insert i (G i)
def reach (G : Board X X) (z : X → X) (i : X) := near G i ∪ near G (z i)
def clash (G : Board X X) (z : X → X) (i j : X) : Prop :=
  j ∈ reach G z i ∨ z j ∈ reach G z i

lemma near_flip (g : Simple G) {i j : X} (h : j ∈ near G i) : i ∈ near G j := by
  rcases mem_insert.mp h with h | h
  · exact mem_insert.mpr (Or.inl h.symm)
  · exact mem_insert_of_mem (g.flip h)

lemma clash_flip (g : Simple G) (z : X → X) (i j : X) (h : clash G z i j) :
    clash G z j i := by
  simp only [clash,reach,mem_union] at h ⊢
  rcases h with (a|a)|(a|a)
  · exact Or.inl (Or.inl (near_flip g a))
  · exact Or.inr (Or.inl (near_flip g a))
  · exact Or.inl (Or.inr (near_flip g a))
  · exact Or.inr (Or.inr (near_flip g a))

lemma clip_card (i : X) (G : Board X X) (Z : Finset X) :
    (#(near G i ∩ Z) : ℤ) ≤ (#(G i ∩ Z) : ℤ) + 1 := by
  have he : near G i ∩ Z ⊆ insert i (G i ∩ Z) := by
    intro j hj
    obtain ⟨h,hz⟩ := mem_inter.mp hj
    rcases mem_insert.mp h with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨h,hz⟩)
  have := card_le_card he
  have := card_insert_le i (G i ∩ Z)
  omega

lemma no_clash_clique (g : Simple G) {z : X → X} {s : Finset X}
    (hi : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j)
    (hu : Uniform (clash G z) s) (hc : #s = 1000) : False := by
  let Z := s ∪ s.image z
  have hcZ : #Z ≤ 2000 := by
    have := card_union_le s (s.image z)
    have := card_image_le (f := z) (s := s)
    unfold Z
    omega
  let D := Z.filter fun i => 200 ≤ #(G i ∩ Z)
  have hh (i : X) (h : i ∈ s) : i ∈ D ∨ z i ∈ D := by
    have ha : i ∈ Z := mem_union_left _ h
    have hb : z i ∈ Z := mem_union_right _ (mem_image_of_mem z h)
    have he := via_pair (t := reach G z i ∩ Z) (u := reach G z i ∩ Z) hi (by
      intro j hj
      have ht : clash G z i j := by
        by_cases hij : i = j
        · subst j; exact Or.inl (mem_union_left _ (mem_insert_self _ _))
        exact hu i h j hj hij
      rcases ht with hy|hy
      · exact Or.inl (mem_inter.mpr ⟨hy,mem_union_left _ hj⟩)
      · exact Or.inr (mem_inter.mpr ⟨hy,mem_union_right _ (mem_image_of_mem z hj)⟩))
    have hl : (#(reach G z i ∩ Z) : ℤ) ≤ (#(near G i ∩ Z) : ℤ) + #(near G (z i) ∩ Z) := by
      apply cover_card
      intro j hj
      obtain ⟨hj,hz⟩ := mem_inter.mp hj
      exact (mem_union.mp hj).imp (fun h => mem_inter.mpr ⟨h,hz⟩)
        (fun h => mem_inter.mpr ⟨h,hz⟩)
    have := clip_card i G Z
    have := clip_card (z i) G Z
    simp only [D,mem_filter,ha,hb,true_and]
    omega
  have hl := via_pair hi hh
  obtain ⟨T,ht,hcT⟩ := exists_subset_card_eq (s := D) (n := 12) (by omega)
  have he := overlap_in (a := 200) (b := 1) (fun i => G i ∩ Z) T Z (by decide)
    (fun i h => by exact_mod_cast (mem_filter.mp (ht h)).2)
    (fun _ _ => inter_subset_right) (by
      intro i _ j _ hij
      have he := (card_le_card (inter_subset_inter
        (show G i ∩ Z ⊆ G i by exact inter_subset_left)
        (show G j ∩ Z ⊆ G j by exact inter_subset_left))).trans (g.free i j hij)
      exact_mod_cast he)
  rw [hcT] at he
  omega

def paired (s : Finset X) (z : X → X) (i x : X) : Prop :=
  (i ∈ s ∧ x = z i) ∨ (x ∈ s ∧ i = z x)

lemma paired.flip {s : Finset X} {z : X → X} {i x : X} (hp : paired s z i x) :
    paired s z x i := Or.symm hp

lemma no_cross {s : Finset X} {z : X → X}
    (hu : Uniform (fun i j => ¬ clash G z i j) s) {i j : X} (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) {a b : X} (ha : a = i ∨ a = z i) (hb : b = j ∨ b = z j) :
    b ∉ near G a := by
  intro he
  have ht : b ∈ reach G z i := by
    rcases ha with h|h
    · rw [h] at he; exact mem_union_left _ he
    · rw [h] at he; exact mem_union_right _ he
  apply hu i hi j hj hne
  rcases hb with h|h
  · exact Or.inl (h ▸ ht)
  · exact Or.inr (h ▸ ht)

lemma paired.ends {s : Finset X} {z : X → X} {i x : X} (hp : paired s z i x) :
    ∃ j ∈ s, (i = j ∧ x = z j) ∨ (i = z j ∧ x = j) := by
  rcases hp with ⟨hi,hx⟩|⟨hx,hi⟩
  · exact ⟨i,hi,Or.inl ⟨rfl,hx⟩⟩
  · exact ⟨x,hx,Or.inr ⟨hi,rfl⟩⟩

lemma paired.only {s : Finset X} {z : X → X}
    (hu : Uniform (fun i j => ¬ clash G z i j) s) {i p x : X}
    (hp : paired s z i p) (hx : paired s z i x) : p = x := by
  obtain ⟨j,hj,h⟩ := hp.ends
  obtain ⟨k,hk,e⟩ := hx.ends
  by_cases hjk : j = k
  · subst k
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases e with ⟨e₁,e₂⟩|⟨e₁,e₂⟩ <;> grind
  · have ha : i = j ∨ i = z j := h.imp And.left And.left
    have hb : i = k ∨ i = z k := e.imp And.left And.left
    exact False.elim (no_cross hu hj hk hjk ha hb (mem_insert_self _ _))



lemma matching_cost (g : Simple G) (ex : Exchange G) {z : X → X} {s H : Finset X}
    (hu : Uniform (fun i j => ¬ clash G z i j) s)
    (hd : ∀ i ∈ s, z i ≠ i) (hn : ∀ i ∈ s, z i ∉ G i)
    (hw : ∀ i ∈ s, ∀ x y, x ∈ G i → x ∈ G y → z i ∈ G y → x ∈ H ∧ y ∈ H) :
    (#s : ℤ) ≤ 101*(#H : ℤ)^2 := by
  classical
  let A : Board X X := fun i => univ.filter fun x =>
    (x ∈ G i ∧ ¬(i ∈ H ∧ x ∈ H)) ∨ paired s z i x
  have mem (i x : X) : x ∈ A i ↔ (x ∈ G i ∧ ¬(i ∈ H ∧ x ∈ H)) ∨ paired s z i x := by
    simp only [A,mem_filter,mem_univ,true_and]
  have hs : dual A = A := by
    apply sym_of_mem
    intro x i h
    rcases (mem i x).mp h with h|h
    · exact (mem x i).mpr (Or.inl ⟨g.flip h.1,fun e => h.2 e.symm⟩)
    · exact (mem x i).mpr (Or.inr h.flip)
  have diag (i : X) : i ∉ A i := by
    intro h
    rcases (mem i i).mp h with ⟨h,_⟩|⟨hi,he⟩|⟨hi,he⟩
    · exact g.diag i h
    · exact hd _ hi he.symm
    · exact hd _ hi he.symm
  have hf : Free A := by
    apply free_extension g.free hs (fun i p => i ∈ s ∧ p = z i)
    · intro i p h hp
      rcases (mem i p).mp h with h|h
      · exact False.elim (hp h.1)
      · exact h
    · rintro i j p x ⟨hi,e⟩ hij hpx hix hjp hjx
      subst p
      have hz : paired s z i (z i) := Or.inl ⟨hi,rfl⟩
      have h₁ : x ∈ G i := by
        rcases (mem i x).mp hix with h|h
        · exact h.1
        · exact False.elim (hpx (paired.only hu hz h))
      have h₂ : z i ∈ G j := by
        rcases (mem j (z i)).mp hjp with h|h
        · exact h.1
        · exact False.elim (hij (paired.only hu hz.flip h.flip))
      rcases (mem j x).mp hjx with h|h
      · exact h.2 (hw i hi x j h₁ h.1 h₂).symm
      · obtain ⟨t,ht,he⟩ := h.ends
        have hx : x = t ∨ x = z t := (he.imp And.right And.right).symm
        by_cases hti : i = t
        · subst t
          exact hx.elim (g.ne h₁) hpx.symm
        · exact no_cross hu hi ht hti (Or.inl (rfl : i = i)) hx (mem_insert_of_mem h₁)
  have he := ex A ⟨hs,diag,hf⟩
  have hh := card_via (s := s) (t := sheet A \ sheet G) (z := fun i => (i,z i))
    (fun _ _ _ _ e => (Prod.mk.inj e).1) (by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_sheet.mpr ((mem i _).mpr (Or.inr (Or.inl ⟨hi,rfl⟩))),
        fun h => hn i hi (mem_sheet.mp h)⟩)
  have hl : sheet G \ sheet A ⊆ H ×ˢ H := by
    rintro ⟨i,x⟩ h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    apply mem_product.mpr
    by_contra hh
    exact hb (mem_sheet.mpr ((mem i x).mpr (Or.inl ⟨mem_sheet.mp ha,hh⟩)))
  have hb : (#(sheet G \ sheet A) : ℤ) ≤ (#H : ℤ)^2 := by
    have := card_le_card hl
    rw [card_product] at this
    rw [sq]
    exact_mod_cast this
  unfold loss at he
  omega

/-- Uniformly few distinct insertions can all be obstructed by edges in a fixed set. -/
lemma blocked (g : Simple G) (ex : Exchange G) {z : X → X} {s H : Finset X}
    (hi : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j)
    (hd : ∀ i ∈ s, z i ≠ i) (hn : ∀ i ∈ s, z i ∉ G i)
    (hw : ∀ i ∈ s, ∀ x y, x ∈ G i → x ∈ G y → z i ∈ G y → x ∈ H ∧ y ∈ H)
    {m : ℕ} (hm : 101*(#H : ℤ)^2 < (m : ℤ)) : #s < ramN 1000 m := by
  by_contra! ht
  rcases ram_bound 1000 m X (clash G z) (clash_flip g z) s ht with
    ⟨t,hsub,hc,hu⟩|⟨t,hsub,hc,hu⟩
  · exact no_clash_clique g (fun i h j e => hi i (hsub h) j (hsub e)) hu hc
  · have he := matching_cost g ex hu (fun i h => hd i (hsub h))
      (fun i h => hn i (hsub h)) (fun i h => hw i (hsub h))
    omega


end
end HMY
