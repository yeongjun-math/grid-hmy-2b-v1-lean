module

public import HMY.SquareCount

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

/-- The two interior labels of each directed three-path. -/
def chainSet (G : Board X X) (i j : X) : Finset (X × X) :=
  univ.filter fun p => p.1 ∈ G i ∧ p.2 ∈ G j ∧ p.2 ∈ G p.1

@[simp] lemma mem_chain {p : X × X} : p ∈ chainSet G i j ↔
    p.1 ∈ G i ∧ p.2 ∈ G j ∧ p.2 ∈ G p.1 := by simp [chainSet]

lemma chain_card (g : Plain G) (i j : X) :
    (#(chainSet G i j):ℤ) = paths G i j := by
  have hc : (#(chainSet G i j):ℤ) = ∑ p : X × X,
      if p.1 ∈ G i ∧ p.2 ∈ G j ∧ p.2 ∈ G p.1 then (1:ℤ) else 0 := by simp [chainSet]
  rw [hc,Fintype.sum_prod_type,paths,g.sym,sum_comm]
  have hi (x y : X) : (if x ∈ G i ∧ y ∈ G j ∧ y ∈ G x then (1:ℤ) else 0) =
      if y ∈ G j then (if x ∈ G i then (if x ∈ G y then 1 else 0) else 0) else 0 := by
    simp only [sym_mem g.sym (i:=y) (j:=x)]
    split_ifs <;> first | rfl | tauto
  simp_rw [hi,← ite_sum_zero,sum_ite_mem]
  simp only [univ_inter,sum_const,nsmul_eq_mul,mul_one]

lemma chain_sub (en : Enlarge A G) (i j : X) : chainSet A i j ⊆ chainSet G i j := by
  intro p hp
  obtain ⟨a,b,c⟩ := mem_chain.mp hp
  exact mem_chain.mpr ⟨en _ a,en _ b,en _ c⟩

lemma path_mono (a : Plain A) (g : Plain G) (en : Enlarge A G) (i j : X) :
    paths A i j ≤ paths G i j := by
  rw [← chain_card a,← chain_card g]
  exact Int.ofNat_le.mpr (card_le_card (chain_sub en _ _))

lemma path_sym (g : Plain G) (i j : X) : paths G i j = paths G j i := by
  have he := paths_dual G i j
  rw [g.sym] at he
  exact he.symm

def trail (i j : X) (p : X × X) : Finset (X × X) :=
  {(i,p.1),(p.1,i),(p.1,p.2),(p.2,p.1),(p.2,j),(j,p.2)}

lemma chain_edge (g : Plain G) {p : X × X} (hp : p ∈ chainSet G i j) :
    trail i j p ⊆ sheet G := by
  intro z hz
  obtain ⟨hx,hy,h⟩ := mem_chain.mp hp
  simp only [trail,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact mem_sheet.mpr hx
  · exact mem_sheet.mpr (g.flip hx)
  · exact mem_sheet.mpr h
  · exact mem_sheet.mpr (g.flip h)
  · exact mem_sheet.mpr (g.flip hy)
  · exact mem_sheet.mpr hy

lemma chain_unique (g : Simple G) (hi : i ≠ j) (hn : j ∉ G i) {p t : X × X}
    (hp : p ∈ chainSet G i j) (ht : t ∈ chainSet G i j) (e : p ≠ t) :
    Disjoint (trail i j p) (trail i j t) := by
  obtain ⟨px,py,pp⟩ := mem_chain.mp hp
  obtain ⟨tx,ty,tt⟩ := mem_chain.mp ht
  have h1 : p.1 ≠ j := fun h => hn (h ▸ px)
  have h2 : p.2 ≠ i := fun h => hn (g.flip (h ▸ py))
  have h3 : t.1 ≠ j := fun h => hn (h ▸ tx)
  have h4 : t.2 ≠ i := fun h => hn (g.flip (h ▸ ty))
  have h5 := g.ne px
  have h6 := g.ne py
  have h7 := g.ne tx
  have h8 := g.ne ty
  have hx : p.1 ≠ t.1 := by
    intro h
    exact e (Prod.ext h (g.free.rect h1 pp (h.symm ▸ tt) py ty))
  have hy : p.2 ≠ t.2 := by
    intro h
    exact e (Prod.ext (g.free.rect h2 (g.flip pp) (h.symm ▸ g.flip tt) px tx) h)
  have hyx : p.1 = t.2 → p.2 ≠ t.1 := by
    intro h h'
    exact g.ne pp (g.free.rect hi (h'.symm ▸ tx) px py (h.symm ▸ ty))
  apply disjoint_left.mpr
  intro z hu hv
  simp only [trail,mem_insert,mem_singleton] at hu hv
  grind only

lemma chain_lost (g : Simple G) (a : Plain A) {p : X × X}
    (hp : p ∈ chainSet G i j) (hn : p ∉ chainSet A i j) :
    2 ≤ (#(trail i j p \ sheet A):ℤ) := by
  obtain ⟨hx,hy,h⟩ := mem_chain.mp hp
  by_contra! hh
  have he := card_le_one.mp (show #(trail i j p \ sheet A) ≤ 1 by omega)
  have step {x y : X} (h1 : (x,y) ∈ trail i j p) (h2 : (y,x) ∈ trail i j p)
      (h3 : y ∈ G x) : y ∈ A x := by
    by_contra h4
    have hl := he _ (mem_sdiff.mpr ⟨h1,fun hs => h4 (mem_sheet.mp hs)⟩)
      _ (mem_sdiff.mpr ⟨h2,fun hs => h4 (a.flip (mem_sheet.mp hs))⟩)
    exact g.ne h3 (Prod.mk.inj hl).2
  apply hn
  exact mem_chain.mpr ⟨step (by simp [trail]) (by simp [trail]) hx,
    step (by simp [trail]) (by simp [trail]) hy,step (by simp [trail]) (by simp [trail]) h⟩

/-- A deleted undirected edge spoils at most one three-path joining
fixed nonadjacent endpoints in a simple C₄-free graph. -/
lemma path_half (g : Simple G) (a : Plain A) (en : Enlarge A G)
    (hi : i ≠ j) (hn : j ∉ G i) :
    2 * (paths G i j - paths A i j) ≤ marks G - marks A := by
  let M := chainSet G i j \ chainSet A i j
  let D := fun p => trail i j p \ sheet A
  have hs : (↑M : Set (X × X)).PairwiseDisjoint D := by
    intro p hp t ht hne
    exact Disjoint.mono sdiff_subset sdiff_subset
      (chain_unique g hi hn (mem_sdiff.mp hp).1 (mem_sdiff.mp ht).1 hne)
  have hb : M.biUnion D ⊆ sheet G \ sheet A := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨chain_edge g.plain (mem_sdiff.mp hp).1 (mem_sdiff.mp hz).1,
      (mem_sdiff.mp hz).2⟩
  have hc : (#(M.biUnion D):ℤ) ≤ loss G A := Int.ofNat_le.mpr (card_le_card hb)
  rw [card_biUnion hs,Nat.cast_sum] at hc
  have ht := (isum_lo (s:=M) (w:=fun p => (#(D p):ℤ)) (fun _ hp =>
    chain_lost g a (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)).trans hc
  have he : #M + #(chainSet A i j) = #(chainSet G i j) :=
    card_sdiff_add_card_eq_card (chain_sub en _ _)
  rw [← chain_card g.plain,← chain_card a,marks_diff,loss_enlarge en]
  omega


end
end HMY
