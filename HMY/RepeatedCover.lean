module

public import HMY.Visit

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

lemma inject_more {f : Y → X} {M : Finset Y} (h : Set.InjOn f ↑M)
    {x : Y} (hn : f x ∉ M.image f) : Set.InjOn f ↑(insert x M) := by
  intro y hy z hz he
  change y ∈ insert x M at hy
  change z ∈ insert x M at hz
  rcases mem_insert.mp hy with rfl|hya <;> rcases mem_insert.mp hz with rfl|hza
  · rfl
  · exact (hn (mem_image.mpr ⟨z,hza,he.symm⟩)).elim
  · exact (hn (mem_image.mpr ⟨y,hya,he⟩)).elim
  · exact h hya hza he

def Independent (M : Finset (X × X)) : Prop :=
  Set.InjOn Prod.fst (↑M : Set (X × X)) ∧ Set.InjOn Prod.snd (↑M : Set (X × X))

lemma cover_pairs (P : X → X → Prop) {z b : ℤ} (hz : 0 ≤ z)
    (bound : ∀ M : Finset (X × X), (∀ p ∈ M, P p.1 p.2) → Independent M → (#M:ℤ) ≤ z →
      (#M:ℤ) ≤ b ∧ (#M:ℤ) < z) :
    ∃ T : Finset X, (#T:ℤ) ≤ 2*b ∧ ∀ v ∉ T, ∀ u ∉ T, ¬P v u := by
  classical
  let C := (univ : Finset (X × X)).powerset.filter fun M =>
    (∀ p ∈ M, P p.1 p.2) ∧ Independent M ∧ (#M:ℤ) ≤ z
  have hh : C.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,?_,?_⟩⟩
    · simp
    · simp [Independent]
    · simpa using hz
  obtain ⟨M,hM,ha⟩ := exists_max_image C card hh
  obtain ⟨_,hp,hi,hs⟩ := mem_filter.mp hM
  obtain ⟨hb,hl⟩ := bound M hp hi hs
  refine ⟨M.image Prod.fst ∪ M.image Prod.snd,?_,?_⟩
  · have := card_union_le (M.image Prod.fst) (M.image Prod.snd)
    have := card_image_le (s:=M) (f:=Prod.fst)
    have := card_image_le (s:=M) (f:=Prod.snd)
    omega
  · intro v hv u hu hvu
    have h1 := not_or.mp (mt mem_union.mpr hv)
    have h2 := not_or.mp (mt mem_union.mpr hu)
    have hn : (v,u) ∉ M := fun h => h1.1 (mem_image.mpr ⟨(v,u),h,rfl⟩)
    have hc : insert (v,u) M ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,
        ⟨inject_more hi.1 h1.1,inject_more hi.2 h2.2⟩,?_⟩
      · intro p h
        rcases mem_insert.mp h with rfl|h
        · exact hvu
        · exact hp _ h
      · rw [card_insert_of_notMem hn]; omega
    have he := ha _ hc
    rw [card_insert_of_notMem hn] at he
    omega

/-- A vertex cover for the graph of pairs of codegree at least two. -/
structure Screen (q h m w : ℤ) (G : Board X X) (S : Finset X) : Prop extends Dense q h G where
  scale : Phase q m w
  bounded : (#(squares G):ℤ) ≤ (m*w^8)^2
  light : Light q G
  size : (#S:ℤ) ≤ 10^40*(m*w^6)
  clear : ∀ i ∉ S, Clear q w G i
  meet : ∀ i j, 0 < R G i j → i ∈ S ∨ j ∈ S

lemma Prepared.screen {J : Finset X} (a : Prepared q h m w G J) :
    ∃ S, Screen q h m w G S := by
  have d := a.scale
  have hw := d.wp; have hm := d.mpos; have hq := d.qp
  obtain ⟨W,hW,hwc⟩ := a.rare
  let P := fun i j => 0 < R G i j ∧ i ∉ W ∧ j ∉ W
  have hb (M : Finset (X × X)) (hp : ∀ p ∈ M, P p.1 p.2) (hi : Independent M)
      (hs : (#M:ℤ) ≤ m*w^8) : (#M:ℤ) ≤ 10^15*(m*w^5) ∧ (#M:ℤ) < m*w^8 := by
    have hl (p) (h' : p ∈ M) : q ≤ 10^14 * expense G p.1 p.2 := by
      obtain ⟨hr,hv,hu⟩ := hp p h'
      exact spent a.toPlain a.sz a.hi d hr (hwc _ hv) (hwc _ hu)
    have h1 := isum_lo hl
    rw [← mul_sum] at h1
    have h2 := visit_upper a.toPlain hi.1 hi.2
    have ht : 0 < m*w^5 := by positivity
    have hh : (#M:ℤ) ≤ 10^15*(m*w^5) := by
      apply le_of_mul_le_mul_right _ hq
      have h3 : (#M:ℤ)^2 ≤ (m*w^8)^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hs
      linarith only [h1,h2,h3,a.bounded,d.old_ratio,sq_nonneg (m*w^8)]
    have := d.absorb (i:=5) (j:=8) (by decide)
    exact ⟨hh,by omega⟩
  obtain ⟨T,hT,hc⟩ := cover_pairs P (by positivity : 0 ≤ m*w^8) hb
  refine ⟨W ∪ T,a.toDense,d,a.bounded,a.light,?_,?_,?_⟩
  · have := card_union_le W T
    have := d.power (i:=5) (j:=6) (by decide)
    omega
  · intro i hi
    exact hwc i (fun h => hi (mem_union_left _ h))
  · intro i j h
    by_contra! hh
    simp only [mem_union,not_or] at hh
    exact hc i hh.1.2 j hh.2.2 ⟨h,hh.1.1,hh.2.1⟩


end Removal

end
end HMY
