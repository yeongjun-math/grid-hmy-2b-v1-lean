module

public import HMY.RotatedCount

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

variable {S : Finset X} {i j u v x y : X}

variable {I : Finset X}

/-- Remove the edges internal to S having an endpoint outside I. -/
def selected (G : Board X X) (S I : Finset X) : Board X X := fun v =>
  if v ∈ S \ I then G v ∩ S else ∅
def reduceGraph (G : Board X X) (S I : Finset X) := cull G (selected G S I)

lemma reduce_plain (g : Plain G) (S I : Finset X) : Plain (reduceGraph G S I) := cull_plain g _
lemma reduce_sub (G : Board X X) (S I : Finset X) : Enlarge (reduceGraph G S I) G :=
  cull_sub _ _
lemma reduce_cost (G : Board X X) (S I : Finset X) :
    loss G (reduceGraph G S I) ≤ 2 * ∑ i ∈ S \ I, touch G S i := by
  apply (cull_cost G (selected G S I)).trans
  have he (i) : (#(selected G S I i):ℤ) = (if i ∈ S \ I then touch G S i else 0) := by
    by_cases h : i ∈ S \ I <;> simp [selected,h,touch]
  simp only [marks,he,sum_ite_mem,univ_inter,le_refl]

lemma marked_end (h : j ∈ reduceGraph G S I i) (hi : i ∈ S) (hj : j ∈ S) : i ∈ I := by
  obtain ⟨h1,h2,_⟩ := in_cull.mp h
  by_contra hn
  apply h2
  rw [selected,ite_eq_left (mem_sdiff.mpr ⟨hi,hn⟩)]
  exact mem_inter.mpr ⟨h1,hj⟩

namespace Screen
variable (a : Screen q h m w G S)
include a

lemma survives (h : around (reduceGraph G S I) i j x y) (hi : i ∈ S) : i ∈ I := by
  have he := a.meet _ _ (opposite a.toPlain (h.turn.mono (reduce_sub G S I)))
  rcases he with hj|hy
  · exact marked_end h.1 hi hj
  · exact marked_end ((reduce_plain a.toPlain _ _).flip h.2.2.2.1) hi hy

lemma last_free : Free (reduceGraph G S ∅) := by
  rw [← empty_squares (reduce_plain a.toPlain _ _)]
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j,k,l⟩ h
  have hh := in_squares.mp h
  rcases a.meet _ _ (opposite a.toPlain (hh.mono (reduce_sub _ _ _))) with h|h
  · exact notMem_empty _ (a.survives hh h)
  · exact notMem_empty _ (a.survives hh.turn.turn h)

lemma reduce_count (I : Finset X) :
    (#(squares (reduceGraph G S I)):ℤ) ≤
      4*(2*(∑ i ∈ I, ∑ k ∈ I, (R G i k)^2) + ∑ i ∈ I, outer G S i) := by
  let A := reduceGraph G S I
  let P := fun z : Quad X => z.1 ∈ I ∧ z.2.2.1 ∈ I
  let Q := fun z : Quad X => z.1 ∈ I ∧ z.2.2.1 ∉ S ∧ z.2.1 ∉ S
  let C := fun z => P z ∨ Q z
  have ht (i j k l : X) (hh : around A i j k l) :
      C (i,j,k,l) ∨ C (j,k,l,i) ∨ C (k,l,i,j) ∨ C (l,i,j,k) := by
    have h0 := a.meet _ _ (opposite a.toPlain (hh.mono (reduce_sub _ _ _)))
    have h2 := a.survives hh
    have h3 := a.survives hh.turn
    have h4 := a.survives hh.turn.turn
    have h5 := a.survives hh.turn.turn.turn
    rcases h0 with hi|hk
    · by_cases hk : k ∈ S
      · exact Or.inl (Or.inl ⟨h2 hi,h4 hk⟩)
      by_cases hj : j ∈ S
      · by_cases hl : l ∈ S
        · exact Or.inr (Or.inl (Or.inl ⟨h3 hj,h5 hl⟩))
        exact Or.inr (Or.inl (Or.inr ⟨h3 hj,hl,hk⟩))
      exact Or.inl (Or.inr ⟨h2 hi,hk,hj⟩)
    · by_cases hi : i ∈ S
      · exact Or.inl (Or.inl ⟨h2 hi,h4 hk⟩)
      by_cases hl : l ∈ S
      · by_cases hj : j ∈ S
        · exact Or.inr (Or.inl (Or.inl ⟨h3 hj,h5 hl⟩))
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5 hl,hj,hi⟩)))
      exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h4 hk,hi,hl⟩)))
  apply (use_rotation A C ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (#((squares A).filter C):ℤ) ≤ #((squares A).filter P) +
      (#((squares A).filter Q):ℤ) := by
    apply cover_card
    intro z hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact hc.imp (fun h => mem_filter.mpr ⟨hz,h⟩) (fun h => mem_filter.mpr ⟨hz,h⟩)
  have hs : squares A ⊆ squares G := square_sub (reduce_sub _ _ _)
  exact he.trans (add_le_add
    (internal_cycles a.toPlain I _ ((filter_subset P _).trans hs) fun z hz => (mem_filter.mp hz).2)
    (a.external_cycles I _ ((filter_subset Q _).trans hs) fun z hz => (mem_filter.mp hz).2))

end Screen

namespace Retained
variable (a : Retained q h m w G S I)
include a

lemma reduce_loss : loss G (reduceGraph G S I) ≤ 10^61*(m*w^11) := by
  have he := reduce_cost G S I
  have hh (i : X) (_ : i ∈ S \ I) : touch G S i ≤ (#S:ℤ) :=
    Int.ofNat_le.mpr (card_le_card inter_subset_right)
  have hw := a.scale.wp; have hm := a.scale.mpos
  have h1 := mul_le_mul a.lost a.size (Int.natCast_nonneg _) (by positivity)
  linarith only [h1,he,isum_hi hh,show 0 ≤ m*w^11 by positivity]

lemma reduce_bound :
    (2*w)^8 * (#(squares (reduceGraph G S I)):ℤ) ≤ q^2 := by
  have hw := a.scale.wp; have hm := a.scale.mpos
  have he := a.toScreen.reduce_count I
  have h1 : (#S:ℤ)^2 ≤ 10^80*(m*w^7)^2 := by
    have hs := a.size.trans (mul_le_mul_of_nonneg_left
      (a.scale.power (i:=6) (j:=7) (by decide)) (by norm_num))
    have hh := sq_le_sq' (by omega : -(10^40*(m*w^7)) ≤ (#S:ℤ)) hs
    linarith only [hh]
  have h2 : q ≤ (m*w^7)^2 := by
    have hh : m*w^12 ≤ m*w^14 := a.scale.power (by decide)
    have ht : 1 ≤ m := hm
    linarith only [a.scale.lower,hh,mul_le_mul_of_nonneg_right ht
      (show 0 ≤ m*w^14 by positivity)]
  apply a.scale.improve
  linarith only [he,a.inner_sum,a.outer_sum,h1,h2,sq_nonneg (m*w^7)]
end Retained


end Removal

end
end HMY
