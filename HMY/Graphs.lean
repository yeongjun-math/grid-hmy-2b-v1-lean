module

public import HMY.Bounds

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def sheet (G : Board X X) : Finset (X × X) := univ.filter fun z => z.2 ∈ G z.1

@[simp] lemma mem_sheet {z : X × X} : z ∈ sheet G ↔ z.2 ∈ G z.1 := by simp [sheet]

lemma sheet_card (G : Board X X) : (#(sheet G) : ℤ) = marks G := by
  have he : (#(sheet G) : ℤ) = ∑ z : X × X, if z.2 ∈ G z.1 then (1:ℤ) else 0 := by
    simp [sheet]
  rw [he, Fintype.sum_prod_type]
  simp [marks]

def loss (G B : Board X X) : ℤ := #(sheet G \ sheet B)
def dist (A B : Board X X) : ℤ := loss A B + loss B A
lemma loss_nn (A B : Board X X) : 0 ≤ loss A B := Int.natCast_nonneg _
lemma dist_nn (A B : Board X X) : 0 ≤ dist A B := add_nonneg (loss_nn _ _) (loss_nn _ _)
@[simp] lemma dist_self (A : Board X X) : dist A A = 0 := by simp [dist,loss]
@[simp] lemma loss_self (A : Board X X) : loss A A = 0 := by simp [loss]
lemma dist_comm (A B : Board X X) : dist A B = dist B A := add_comm _ _

lemma marks_diff (A B : Board X X) : marks A - marks B = loss A B - loss B A := by
  rw [← sheet_card, ← sheet_card]
  unfold loss
  have h1 := card_sdiff_add_card_inter (sheet A) (sheet B)
  have h2 := card_sdiff_add_card_inter (sheet B) (sheet A)
  rw [inter_comm] at h2
  omega

lemma loss_tri (A B G : Board X X) : loss A G ≤ loss A B + loss B G := by
  apply cover_card
  intro z hz
  obtain ⟨ha,hg⟩ := mem_sdiff.mp hz
  by_cases hb : z ∈ sheet B
  · exact Or.inr (mem_sdiff.mpr ⟨hb,hg⟩)
  · exact Or.inl (mem_sdiff.mpr ⟨ha,hb⟩)

lemma dist_tri (A B G : Board X X) : dist A G ≤ dist A B + dist B G := by
  have := loss_tri A B G
  have := loss_tri G B A
  unfold dist
  omega

lemma loss_enlarge (he : Enlarge G B) : loss G B = 0 := by
  have hs : sheet G ⊆ sheet B := fun z hz => mem_sheet.mpr (he z.1 (mem_sheet.mp hz))
  simp [loss, sdiff_eq_empty_iff_subset.mpr hs]

lemma marks_mono (he : Enlarge G B) : marks G ≤ marks B := by
  have := loss_enlarge he
  have := loss_nn B G
  have := marks_diff G B
  omega

lemma Free.sub {G A : Board X Y} (hg : Free G) (he : Enlarge A G) : Free A :=
  fun i j hij => (card_le_card (inter_subset_inter (he i) (he j))).trans (hg i j hij)

lemma Free.rect {G : Board X Y} (hg : Free G) {i j : X} {x p : Y}
    (hij : i ≠ j) (hip : p ∈ G i) (hix : x ∈ G i) (hjp : p ∈ G j) (hjx : x ∈ G j) :
    p = x := card_le_one.mp (hg i j hij) _ (mem_inter.mpr ⟨hip,hjp⟩) _
      (mem_inter.mpr ⟨hix,hjx⟩)

lemma free_of_rect {G : Board X Y}
    (he : ∀ i j p x, i ≠ j → p ≠ x → p ∈ G i → x ∈ G i → p ∈ G j → x ∈ G j → False) :
    Free G := by
  intro i j hij
  apply card_le_one.mpr
  intro p hp x hx
  obtain ⟨hp,hq⟩ := mem_inter.mp hp
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  exact by_contra fun h => he i j p x hij h hp hx hq hy

lemma sym_of_mem (hs : ∀ i j, i ∈ B j → j ∈ B i) : dual B = B := by
  funext i
  ext j
  exact mem_dual.trans ⟨hs _ _,hs _ _⟩

structure Simple (G : Board X X) : Prop where
  sym : dual G = G
  diag : ∀ i, i ∉ G i
  free : Free G

lemma Simple.flip (g : Simple G) {i x : X} (hx : x ∈ G i) : i ∈ G x :=
  (sym_mem g.sym).mp hx

lemma Simple.ne (g : Simple G) {i x : X} (hx : x ∈ G i) : x ≠ i :=
  fun e => g.diag i (e ▸ hx)

def Exchange (G : Board X X) : Prop :=
  ∀ B : Board X X, Simple B → loss B G ≤ 101*loss G B

def score (H G : Board X X) : ℤ := 3*marks G - dist H G

theorem best_graph (H : Board X X) (hH : Simple H) (s : Board X X → ℤ) :
    ∃ G : Board X X, Simple G ∧ ∀ B, Simple B → s B ≤ s G := by
  classical
  let T := univ.filter (fun B : Board X X => Simple B)
  have hT : T.Nonempty := ⟨H,mem_filter.mpr ⟨mem_univ _,hH⟩⟩
  obtain ⟨G,hg,he⟩ := exists_max_image T s hT
  exact ⟨G,(mem_filter.mp hg).2,fun B hb => he B (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩

lemma score_best (H : Board X X) (hH : Simple H) :
    ∃ G : Board X X, Simple G ∧ Exchange G ∧ 3*marks H + dist H G ≤ 3*marks G := by
  obtain ⟨G,hg,he⟩ := best_graph H hH (score H)
  refine ⟨G,hg,?_,?_⟩
  · intro B hb
    have h := he B hb
    unfold score at h
    have h1 := dist_tri H G B
    have h2 := marks_diff B G
    have := loss_nn G B
    unfold dist at *
    omega
  · have h := he H hH
    rw [score,dist_self,score] at h
    omega

lemma marks_best (H : Board X X) (hH : Simple H) :
    ∃ G : Board X X, Simple G ∧ Exchange G ∧ marks H ≤ marks G := by
  obtain ⟨G,hg,he⟩ := best_graph H hH marks
  refine ⟨G,hg,?_,he H hH⟩
  intro B hb
  have := he B hb
  have := marks_diff B G
  have := loss_nn G B
  omega

/-- It suffices to rule out rectangles with a new corner in one orientation. -/
lemma free_extension (hg : Free G) (hs : dual B = B) (P : X → X → Prop)
    (hn : ∀ i p, p ∈ B i → p ∉ G i → P i p ∨ P p i)
    (he : ∀ i j p x, P i p → i ≠ j → p ≠ x → x ∈ B i → p ∈ B j → x ∈ B j → False) :
    Free B := by
  have old (i j p x : X) (hij : i ≠ j) (hpx : p ≠ x) (hip : p ∈ B i) (hix : x ∈ B i)
      (hjp : p ∈ B j) (hjx : x ∈ B j) : p ∈ G i := by
    by_contra hh
    rcases hn i p hip hh with hp | hp
    · exact he i j p x hp hij hpx hix hjp hjx
    · exact he p x i j hp hpx hij ((sym_mem hs).mp hjp) ((sym_mem hs).mp hix)
        ((sym_mem hs).mp hjx)
  apply free_of_rect
  intro i j p x hij hpx hip hix hjp hjx
  exact hpx (hg.rect hij (old i j p x hij hpx hip hix hjp hjx)
    (old i j x p hij hpx.symm hix hip hjx hjp)
    (old j i p x hij.symm hpx hjp hjx hip hix)
    (old j i x p hij.symm hpx.symm hjx hjp hix hip))


end
end HMY
