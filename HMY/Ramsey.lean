module

public import HMY.Weights

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def Uniform (R : X → X → Prop) (s : Finset X) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j

lemma uniform_insert {R : X → X → Prop} (hr : ∀ x y, R x y → R y x)
    {i : X} {s : Finset X} (hs : Uniform R s) (ht : ∀ j ∈ s, R i j) :
    Uniform R (insert i s) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl|ha
  · rcases mem_insert.mp hb with h|hb
    · exact False.elim (hab h.symm)
    · exact ht b hb
  rcases mem_insert.mp hb with he|hb
  · subst b; exact hr _ _ (ht a ha)
  · exact hs a ha b hb hab

/-- A finite Ramsey bound is sufficient. Keeping its size abstract avoids large powers. -/
def Ram (a b n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (R : X → X → Prop),
    (∀ i j, R i j → R j i) → ∀ s : Finset X, n ≤ #s →
      (∃ t ⊆ s, #t = a ∧ Uniform R t) ∨
      (∃ t ⊆ s, #t = b ∧ Uniform (fun i j => ¬ R i j) t)

theorem ramsey (a b : ℕ) : ∃ n, Ram a b n := by
  classical
  induction a generalizing b with
  | zero =>
    refine ⟨0,?_⟩
    intro X _ _ R _ s _
    exact Or.inl ⟨∅,empty_subset _,card_empty,by simp [Uniform]⟩
  | succ a h₁ =>
    induction b with
    | zero =>
      refine ⟨0,?_⟩
      intro X _ _ R _ s _
      exact Or.inr ⟨∅,empty_subset _,card_empty,by simp [Uniform]⟩
    | succ b h₂ =>
      obtain ⟨m,hm⟩ := h₁ (b+1)
      obtain ⟨n,hn⟩ := h₂
      refine ⟨m+n+1,?_⟩
      intro X _ _ R hr s hs
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #s)
      let s₁ := (s.erase i).filter (R i)
      let s₂ := (s.erase i).filter (fun j => ¬ R i j)
      have hsub₁ : s₁ ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hsub₂ : s₂ ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hc : (#(s.erase i) : ℤ) ≤ (#s₁ : ℤ) + #s₂ := by
        apply cover_card
        intro j hj
        by_cases hij : R i j
        · exact Or.inl (mem_filter.mpr ⟨hj,hij⟩)
        · exact Or.inr (mem_filter.mpr ⟨hj,hij⟩)
      have he := card_erase_add_one hi
      by_cases h : m ≤ #s₁
      · rcases hm X R hr s₁ h with ⟨t,ht,htc,hu⟩|⟨t,ht,htc,hu⟩
        · left
          have hni : i ∉ t := fun hit => notMem_erase i s (mem_filter.mp (ht hit)).1
          exact ⟨insert i t, insert_subset hi (ht.trans hsub₁),
            by rw [card_insert_of_notMem hni,htc],
            uniform_insert hr hu (fun _ hj => (mem_filter.mp (ht hj)).2)⟩
        · exact Or.inr ⟨t,ht.trans hsub₁,htc,hu⟩
      · rcases hn X R hr s₂ (by omega) with ⟨t,ht,htc,hu⟩|⟨t,ht,htc,hu⟩
        · exact Or.inl ⟨t,ht.trans hsub₂,htc,hu⟩
        · right
          have hni : i ∉ t := fun hit => notMem_erase i s (mem_filter.mp (ht hit)).1
          exact ⟨insert i t, insert_subset hi (ht.trans hsub₂),
            by rw [card_insert_of_notMem hni,htc],
            uniform_insert (fun x y h e => h (hr y x e)) hu
              (fun _ hj => (mem_filter.mp (ht hj)).2)⟩

def ramN (a b : ℕ) : ℕ := Classical.choose (ramsey a b)
lemma ram_bound (a b : ℕ) : Ram a b (ramN a b) := Classical.choose_spec (ramsey a b)

omit [Fintype X] [Fintype Y] in
lemma card_via {s : Finset X} {t : Finset Y} {z : X → Y}
    (hi : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j) (hs : ∀ i ∈ s, z i ∈ t) :
    #s ≤ #t :=
  card_le_card_of_injOn z (fun i h => hs i h) (fun i h j g => hi i h j g)

omit [Fintype X] in
lemma via_pair {s t u : Finset X} {z : X → X}
    (hi : ∀ i ∈ s, ∀ j ∈ s, z i = z j → i = j) (hs : ∀ i ∈ s, i ∈ t ∨ z i ∈ u) :
    (#s : ℤ) ≤ (#t : ℤ) + #u := by
  have he := card_via (s := s \ t) (t := u) (z := z)
    (fun i h j g => hi i (mem_sdiff.mp h).1 j (mem_sdiff.mp g).1)
    (fun i h => (hs i (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)
  have := cut_bound s t
  omega

omit [Fintype X] in
lemma triple_card {s : Finset X} (hs : 3 ≤ #s) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #s)
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < #(s.erase i))
  have := card_erase_add_one hj
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < #((s.erase i).erase j))
  obtain ⟨hkj,hk⟩ := mem_erase.mp hk
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  exact ⟨i,hi,j,hj,k,hk,hji.symm,hki.symm,hkj.symm⟩

lemma fiber_size {s : Finset X} {t : Finset Y} (z : X → Y)
    (hs : ∀ i ∈ s, z i ∈ t) {a : ℤ} (ht : (#t : ℤ)*a < (#s : ℤ)) :
    ∃ y ∈ t, a < (#(s.filter fun i => z i = y) : ℤ) := by
  by_contra! he
  let U (y : Y) := s.filter fun i => z i = y
  have hh : s ⊆ t.biUnion U := fun i hi =>
    mem_biUnion.mpr ⟨z i,hs i hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have h1 := (card_le_card hh).trans card_biUnion_le
  have h2 := isum_hi he
  have h3 : (#s : ℤ) ≤ ∑ y ∈ t, (#(U y) : ℤ) := by exact_mod_cast h1
  exact (not_lt_of_ge (h3.trans h2)) ht


end
end HMY
