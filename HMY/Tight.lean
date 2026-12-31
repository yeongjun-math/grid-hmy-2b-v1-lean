module

public import HMY.Cross

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma cp_cap (hs : dual B = B) {d : ℤ} (hd : ∀ x, posW q B x ≤ d) (i : X) :
    cp q B i ≤ J q B i * d := by
  rw [sym_J hs]
  have he : cp q B i = ∑ x ∈ B i ∩ thin q B, posW q B x := by
    symm
    apply sum_subset inter_subset_left
    intro x hx hn
    have h : x ∉ thin q B := fun he => hn (mem_inter.mpr ⟨hx,he⟩)
    simp [posW, max_eq_right (not_lt.mp (mt mem_thin.mpr h))]
  rw [he]
  exact isum_hi fun x _ => hd x

lemma J_le_cp (hs : dual B = B) (q : ℤ) (i : X) : J q B i ≤ cp q B i := by
  rw [sym_J hs]
  have he := isum_lo (s := B i ∩ thin q B) (a := 1) (w := posW q B) (by
    intro x hx
    have := mem_thin.mp (mem_inter.mp hx).2
    unfold posW
    omega)
  rw [mul_one] at he
  exact he.trans (weight_mono (pos_nn q B) inter_subset_left)

lemma f_mono {B A : Board X Y} (en : Enlarge A B) (q : ℤ) (i : X) :
    f q B i ≤ f q A i := by
  have := card_le_card (en i)
  unfold f
  omega

lemma pos_mono (en : Enlarge A B) (q : ℤ) (i : X) : posW q B i ≤ posW q A i :=
  max_le_max (f_mono en q i) le_rfl

lemma extra_loop (l : Looped G A) (m : Looped G B) (en : Enlarge A B) {i : X}
    (hd : B i ≠ A i) : i ∉ A i ∧ i ∈ B i ∧ B i = insert i (A i) := by
  have ht : B i ⊆ insert i (A i) := by
    intro x hx
    by_cases he : x = i
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (l.en _ (m.off hx he))
  have hn : i ∉ A i := by
    intro hh
    rw [insert_eq_of_mem hh] at ht
    exact hd (Subset.antisymm ht (en i))
  have hi : i ∈ B i := by
    by_contra hh
    apply hd
    exact Subset.antisymm (fun x hx => l.en _ (m.off hx (fun he => hh (he ▸ hx)))) (en i)
  exact ⟨hn,hi,Subset.antisymm ht (insert_subset hi (en i))⟩

lemma add_diag (l : Looped G A) {i : X} (hp : paths A i i = 0) :
    Looped G (addCell A i i) := by
  refine ⟨l.simple,free_addCell l.free hp,by simp [l.sym],l.en.trans (enlarge_cell _ _ _),?_⟩
  intro j x hx hn
  rcases (mem_addCell A i j i x).mp hx with h|⟨hj,hx⟩
  · exact l.off h hn
  · exact False.elim (hn (hx.trans hj.symm))

lemma maximal_diag (l : Looped G A) :
    ∃ B, Looped G B ∧ Enlarge A B ∧ ∀ i, i ∉ B i → 0 < paths B i i := by
  classical
  let T := univ.filter fun B : Board X X => Looped G B ∧ Enlarge A B
  have ht : T.Nonempty := ⟨A,mem_filter.mpr ⟨mem_univ _,l,fun _ => Subset.refl _⟩⟩
  obtain ⟨B,hb,hc⟩ := exists_max_image T marks ht
  obtain ⟨m,en⟩ := (mem_filter.mp hb).2
  refine ⟨B,m,en,?_⟩
  intro i hi
  by_contra! hn
  have ha := add_diag m (le_antisymm hn (paths_nn _ _ _))
  have hh := hc (addCell B i i) (mem_filter.mpr ⟨mem_univ _,ha,en.trans (enlarge_cell _ _ _)⟩)
  have hd := deficit_addCell 0 hi
  rw [deficit_eq,deficit_eq] at hd
  omega

structure Tight (q h : ℤ) (G B : Board X X) : Prop where
  e : Bounds q h B
  w : Large q
  l : Looped G B
  ex : Exchange G
  lo : ∀ i, 0 ≤ f q B i
  hi : ∀ i, posW q B i ≤ 10^7
  small : ∀ i, 10^10 * cp q B i ≤ q
  paths : ∀ i, i ∉ B i → 0 < HMY.paths B i i

namespace Sparse
variable (a : Sparse q h G A) (cap : ∀ x, posW q A x ≤ 10^7)
include a cap

lemma pre_small (i : X) : 10^11 * cp q A i ≤ q := by
  have := cp_cap a.e.sym cap i
  have := a.few i
  omega

lemma pre_nonneg (i : X) : 0 ≤ f q A i := by
  have he := a.e.miss_hi i
  have hq := a.w.base
  have hh := a.pre_small cap i
  by_contra! hn
  have hf : f q A i ≤ -1 := by omega
  nlinarith

lemma no_extra_full (m : Looped G B) (en : Enlarge A B) (i : X) : 0 ≤ f q B i := by
  have h0 := a.pre_nonneg cap i
  by_cases he : B i = A i
  · simpa only [f,he] using h0
  obtain ⟨hn,hi,hh⟩ := extra_loop a.l m en he
  have hp := safe_of_enlarge en m.free hn hi
  rw [paths_eq a.e.free hn,a.e.sym,sym_r a.e.sym] at hp
  have h1 := card_le_card (inter_subset_left (s₁ := miss A i) (s₂ := A i))
  have hv := a.e.miss_hi i
  have := a.pre_small cap i
  have := a.w.base
  have ht : f q A i ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hv
    unfold f at hz
    omega
  unfold f
  rw [hh,card_insert_of_notMem hn]
  unfold f at ht h0
  omega

theorem tighten : ∃ B, Tight q h G B := by
  obtain ⟨B,m,en,hm⟩ := maximal_diag a.l
  have hn := a.no_extra_full cap m en
  have hl (x : X) : posW q B x ≤ 10^7 := (pos_mono en _ x).trans (cap x)
  have hq := a.w.base
  have hb : Bounds q h B := by
    refine ⟨a.e.large,a.e.bot,a.e.top,a.e.size,m.free,m.sym,?_,?_,?_,?_⟩
    · intro i; have := hl i; omega
    · intro i; have := hn i; omega
    · have he : plusMass q B ≤ plusMass q A := sum_le_sum fun x _ => pos_mono en _ _
      have := a.e.P
      omega
    · have he : negMass q B = 0 := by
        apply sum_eq_zero
        intro x _
        unfold negW
        have := hn x
        omega
      omega
  refine ⟨B,hb,a.w,m,a.ex,hn,hl,?_,hm⟩
  intro i
  have he := a.pre_small cap i
  have hv : cp q B i ≤ cp q A i + 10^7 := by
    have hsub : B i ⊆ insert i (A i) := by
      intro x hx
      by_cases h : x = i
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (a.l.en _ (m.off hx h))
    have ht := (sum_le_sum (s := B i) (fun x _ => pos_mono en q x)).trans
      (weight_mono (pos_nn q A) hsub)
    have hw := cap i
    have := pos_nn q A i
    unfold cp load
    by_cases h : i ∈ A i
    · rw [insert_eq_of_mem h] at ht; omega
    · rw [sum_insert h] at ht; omega
  omega
end Sparse


end
end HMY
