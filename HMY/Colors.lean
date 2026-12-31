module

public import HMY.SplitBound

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def discord (F : Finset (X × X)) (c : X → X) :=
  F.filter fun z => c z.1 ≠ c z.2

lemma merge_colors (F : Finset (X × X)) (hs : ∀ i j, (i,j) ∈ F → (j,i) ∈ F)
    (T : Finset X) (c : X → X) :
    ∃ d : X → X, (∀ i j, c i = c j → d i = d j) ∧
      (∀ i j, (i,j) ∈ F → d i = d j) ∧
      2*(#(T.image c) : ℤ) ≤ (#(discord F c) : ℤ) + 2*(#(T.image d) : ℤ) := by
  by_cases h : discord F c = ∅
  · refine ⟨c,fun _ _ he => he,?_,by simp [h]⟩
    intro i j hi
    by_contra hn
    have he : (i,j) ∈ discord F c := mem_filter.mpr ⟨hi,hn⟩
    rw [h] at he
    exact notMem_empty _ he
  obtain ⟨⟨i,j⟩,hp⟩ := ne_empty_iff_nonempty.mp h
  obtain ⟨hh,hne⟩ := mem_filter.mp hp
  change c i ≠ c j at hne
  have hp' : (j,i) ∈ discord F c := mem_filter.mpr ⟨hs i j hh,hne.symm⟩
  have hij : (i,j) ≠ (j,i) := fun he => hne (congrArg c (Prod.mk.inj he).1)
  let b (x : X) := if c x = c i then c j else c x
  have hb (a u : X) (e : c a = c u) : b a = b u := by simp [b,e]
  have he : b i = b j := by simp [b]
  have hl : #(discord F b)+2 ≤ #(discord F c) := by
    have ht : discord F b ⊆ ((discord F c).erase (j,i)).erase (i,j) := by
      rintro ⟨x,y⟩ hz
      obtain ⟨ha,hb'⟩ := mem_filter.mp hz
      change b x ≠ b y at hb'
      have hv : (x,y) ∈ discord F c := mem_filter.mpr ⟨ha,fun h => hb' (hb x y h)⟩
      have h1 : (x,y) ≠ (i,j) := by rintro h; cases h; exact hb' he
      have h2 : (x,y) ≠ (j,i) := by rintro h; cases h; exact hb' he.symm
      exact mem_erase.mpr ⟨h1,mem_erase.mpr ⟨h2,hv⟩⟩
    have := card_le_card ht
    have := card_erase_add_one hp'
    have := card_erase_add_one (mem_erase.mpr ⟨hij,hp⟩)
    omega
  have hc : #(T.image c) ≤ #(T.image b)+1 := by
    have hsub : T.image c ⊆ insert (c i) (T.image b) := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      by_cases h : c u = c i
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_image.mpr ⟨u,hu,by simp [b,h]⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  obtain ⟨d,hd,he,ht⟩ := merge_colors F hs T b
  exact ⟨d,fun a u e => hd a u (hb a u e),he,by omega⟩
termination_by #(discord F c)
decreasing_by
  unfold b at hl
  omega

def Coherent (A : Board X X) (T : Finset X) (c : X → X) : Prop :=
  ∀ x, x ∉ T → ∀ y ∈ A x, y ∈ T → c x = c y

def uniqueTouch (A : Board X X) (T : Finset X) : Prop :=
  ∀ x y z, y ∈ A x → y ∈ T → z ∈ A x → z ∈ T → y = z

lemma one_touch (g : Simple G) (w : X) : uniqueTouch (mute G w) (G w) := by
  intro x y z hy ht hz hu
  have h₁ := mem_mute.mp hy
  have h₂ := mem_mute.mp hz
  exact g.free.rect h₁.2.1 h₁.1 h₂.1 ht hu

lemma initial_colors {T : Finset X} (ht : uniqueTouch A T) :
    ∃ c : X → X, Coherent A T c ∧ T.image c = T := by
  classical
  have he (x : X) : ∃ y, (x ∈ T → y=x) ∧
      (x ∉ T → ∀ z ∈ A x, z ∈ T → y = z) := by
    by_cases hx : x ∈ T
    · exact ⟨x,fun _ => rfl,fun h => False.elim (h hx)⟩
    by_cases h : (A x ∩ T).Nonempty
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,fun hn => False.elim (hx hn),fun _ u hu ht' =>
        ht x z u (mem_inter.mp hz).1 (mem_inter.mp hz).2 hu ht'⟩
    · exact ⟨x,fun _ => rfl,fun _ z hz he => False.elim (h ⟨z,mem_inter.mpr ⟨hz,he⟩⟩)⟩
  choose c hc using he
  refine ⟨c,?_,?_⟩
  · intro x hx y hy h
    exact ((hc x).2 hx y hy h).trans ((hc y).1 h).symm
  · calc
      _ = T.image id := image_congr (fun x hx => (hc x).1 hx)
      _ = _ := image_id



def Looks (A : Board X X) (T : Finset X) (c : X → X) (x y : X) : Prop :=
  ∃ z ∈ A x ∩ T, c z = c y

lemma color_pairs {T : Finset X} {w : X} {Q : Board X X} (p : AwayPlane q w Q)
    (a : Simple A) (ht : uniqueTouch A T) (hw : w ∉ T) {c : X → X} (hc : Coherent A T c)
    (hd : ∀ i j, (i,j) ∈ sheet Q \ sheet A → c i = c j)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) (hne : c x ≠ c y) :
    Looks A T c x y ∨ Looks A T c y x := by
  have old (i j : X) (h : j ∈ Q i) : j ∈ A i ∨ c i = c j := by
    by_cases he : j ∈ A i
    · exact Or.inl he
    · exact Or.inr (hd i j (mem_sdiff.mpr ⟨mem_sheet.mpr h,fun e => he (mem_sheet.mp e)⟩))
  by_cases hj : y ∈ Q x
  · exact Or.inl ⟨y,mem_inter.mpr ⟨(old x y hj).resolve_right hne,hy⟩,rfl⟩
  have h₁ : x ≠ w := fun e => hw (e ▸ hx)
  have h₂ : y ≠ w := fun e => hw (e ▸ hy)
  obtain ⟨z,hz⟩ := p.diameter x h₁ y h₂ (fun e => hne (congrArg c e)) hj
  have hxz := old x z (mem_inter.mp hz).1
  have hyz := old y z (mem_inter.mp hz).2
  by_cases h : z ∈ T
  · rcases hxz with h₁|h₁ <;> rcases hyz with h₂|h₂
    · exact False.elim (hne (congrArg c (ht z x y (a.flip h₁) hx (a.flip h₂) hy)))
    · exact Or.inl ⟨z,mem_inter.mpr ⟨h₁,h⟩,h₂.symm⟩
    · exact Or.inr ⟨z,mem_inter.mpr ⟨h₂,h⟩,h₁.symm⟩
    · exact False.elim (hne (h₁.trans h₂.symm))
  · have h₁ : c x = c z := hxz.elim (fun e => (hc z h x (a.flip e) hx).symm) id
    have h₂ : c y = c z := hyz.elim (fun e => (hc z h y (a.flip e) hy).symm) id
    exact False.elim (hne (h₁.trans h₂.symm))

lemma only_two_colors {T : Finset X} {c : X → X} (a : Simple A) (ht : uniqueTouch A T)
    (h : ∀ x ∈ T, ∀ y ∈ T, c x ≠ c y → Looks A T c x y ∨ Looks A T c y x) :
    #(T.image c) ≤ 2 := by
  have one (x y z : X) (h₁ : Looks A T c x y) (h₂ : Looks A T c x z) : c y = c z := by
    obtain ⟨u,hu,eu⟩ := h₁
    obtain ⟨v,hv,ev⟩ := h₂
    have he := ht x u v (mem_inter.mp hu).1 (mem_inter.mp hu).2
      (mem_inter.mp hv).1 (mem_inter.mp hv).2
    exact eu.symm.trans ((congrArg c he).trans ev)
  have no (x y z : X) (hx : x ∈ T) (hz : z ∈ T) (hxy : c x ≠ c y)
      (hxz : c x ≠ c z) (hyz : c y ≠ c z) (hl : Looks A T c x y) : False := by
    obtain ⟨u,hu,he⟩ := hl
    obtain ⟨ha,hb⟩ := mem_inter.mp hu
    have hxu : Looks A T c x u := ⟨u,mem_inter.mpr ⟨ha,hb⟩,rfl⟩
    have hux : Looks A T c u x := ⟨x,mem_inter.mpr ⟨a.flip ha,hx⟩,rfl⟩
    have huz : c u ≠ c z := fun e => hyz (he.symm.trans e)
    have hzx := (h x hx z hz hxz).resolve_left (fun e => huz (one x u z hxu e))
    have hzu := (h u hb z hz huz).resolve_left (fun e => hxz (one u x z hux e))
    exact hxy ((one z x u hzx hzu).trans he)
  by_contra! hh
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := triple_card (by omega : 3 ≤ #(T.image c))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  exact (h i hi j hj hxy).elim (no i j k hi hk hxy hxz hyz)
    (no j i k hj hk hxy.symm hyz hxz)


end
end HMY
