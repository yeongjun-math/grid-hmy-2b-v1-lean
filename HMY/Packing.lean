module

public import HMY.Missing

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def Packing (B : Board X X) (S : Finset X) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → B i ∩ B j = ∅
def doubles (q : ℤ) (B : Board X X) := (thin q B).filter (fun x => f q B x = 2)
@[simp] lemma mem_doubles {i : X} :
    i ∈ doubles q B ↔ f q B i = 2 := by simp [doubles]; omega

lemma Packing.sub {S T : Finset X} (p : Packing B T) (h : S ⊆ T) : Packing B S :=
  fun i hi j hj => p i (h hi) j (h hj)

lemma Packing.sum {T : Finset X} (p : Packing B T) :
    ∑ i ∈ T, (#(B i) : ℤ) ≤ (Fintype.card X : ℤ) := by
  have hd : (↑T : Set X).PairwiseDisjoint B := by
    intro i hi j hj hn
    exact disjoint_iff_inter_eq_empty.mpr (p i hi j hj hn)
  have he := card_le_univ (T.biUnion B)
  rw [card_biUnion hd] at he
  exact_mod_cast he

lemma Packing.one {T : Finset X} (p : Packing B T) (hs : dual B = B) (x : X) :
    #(B x ∩ T) ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hx,hi⟩ := mem_inter.mp hi
  obtain ⟨hy,hj⟩ := mem_inter.mp hj
  by_contra he
  exact disj_at (p i hi j hj he) ((sym_mem hs).mp hx) ((sym_mem hs).mp hy)

lemma pack_extend {S T : Finset X} (p : Packing B S) (h : S ⊆ T) :
    ∃ U : Finset X, S ⊆ U ∧ U ⊆ T ∧ Packing B U ∧
      ∀ i ∈ T \ U, ∃ j ∈ U, B i ∩ B j ≠ ∅ := by
  classical
  let C := T.powerset.filter (fun U => S ⊆ U ∧ Packing B U)
  have hh : C.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr h,Subset.refl _,p⟩⟩
  obtain ⟨U,hU,ha⟩ := exists_max_image C card hh
  obtain ⟨hu,hs,hp⟩ := mem_filter.mp hU
  have ht := mem_powerset.mp hu
  refine ⟨U,hs,ht,hp,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  by_contra! he
  have h' : Packing B (insert i U) :=
    uniform_insert (R := fun x y => B x ∩ B y = ∅)
      (fun x y h => by rwa [inter_comm]) hp he
  have hc := ha (insert i U) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hi ht),hs.trans (subset_insert _ _),h'⟩)
  rw [card_insert_of_notMem hn] at hc
  omega

structure Budget (q h : ℤ) (G B : Board X X) : Prop where
  a : Tight q h G B
  total : deficit q G ≤ 2*q-2
  base : 0 ≤ h

namespace Budget
variable (d : Budget q h G B)
include d
lemma bound : deficit q B ≤ 2*q-2 := by
  have := d.total
  have := marks_mono d.a.l.en
  rw [deficit_eq] at *
  omega

lemma two_def (i : X) : f q B i ≤ 2 := by
  have := card_le_card (show gaps q B i ⊆ thin q B from inter_subset_right)
  have := d.a.gap_lo i
  have := (card_thin_le d.a.bd).trans d.bound
  have hq := d.a.w.base
  by_contra! he
  have := mul_le_mul_of_nonneg_left (show 3 ≤ f q B i by omega) (by omega : 0 ≤ q)
  omega

lemma def_set (S : Finset X) : ∑ i ∈ S, f q B i =
    (#(S ∩ thin q B) : ℤ) + #(S ∩ doubles q B) := by
  rw [inter_comm S,card_inter_sum,inter_comm S,card_inter_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := d.two_def i
  have := d.a.lo i
  simp only [mem_thin,mem_doubles]
  split <;> split <;> omega

lemma total_count : deficit q B = (#(thin q B) : ℤ) + #(doubles q B) := by
  simpa [deficit] using d.def_set univ

lemma thin_lim : (#(thin q B) : ℤ) ≤ 2*q-2 := (card_thin_le d.a.bd).trans d.bound

lemma double_lim : (#(doubles q B) : ℤ) ≤ 10^16 := by
  by_cases hz : doubles q B = ∅
  · rw [hz,card_empty]; omega
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hz
  have ht := d.a.gap_lo i
  rw [mem_doubles] at hi
  rw [hi] at ht
  have := card_le_card (show gaps q B i ⊆ thin q B from inter_subset_right)
  have := d.total_count
  have := d.bound
  omega

lemma packing_lim {T : Finset X} (p : Packing B T) : (#T : ℤ) ≤ q+1 := by
  have he := p.sum
  have ht : ∑ i ∈ T, (#(B i) : ℤ) =
      (#T : ℤ)*(q+1) - ∑ i ∈ T, f q B i := by
    simp_rw [deg_f q B]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [ht,d.def_set,d.a.e.size] at he
  have h₁ := card_le_card (inter_subset_left (s₁ := T) (s₂ := thin q B))
  have h₂ := card_le_card (inter_subset_right (s₁ := T) (s₂ := doubles q B))
  have h₃ := d.double_lim
  have hh := d.a.e.top
  have hq := d.a.w.base
  by_contra! hc
  have hs := mul_le_mul_of_nonneg_right (by omega : q+2 ≤ (#T : ℤ)) (by omega : 0 ≤ q)
  linarith

lemma double_meets_all {x y : X} (hx : x ∈ doubles q B) (hy : y ∈ thin q B)
    (hn : x ≠ y) : B x ∩ B y = ∅ := by
  by_contra hh
  have he := d.a.short_common hn hh
  have hu := two_in (show gaps q B x ⊆ thin q B from inter_subset_right)
    (show gaps q B y ⊆ thin q B from inter_subset_right)
  have ht := d.a.gap_lo x
  rw [mem_doubles.mp hx] at ht
  have := d.a.gap_pos hy
  have := d.thin_lim
  have := d.a.w.base
  omega

lemma big_pack {x y : X} (hx : x ∈ thin q B) (hy : y ∈ thin q B)
    (hn : x ≠ y) (hxy : B x ∩ B y ≠ ∅) :
    ∃ T, Packing B T ∧ T ⊆ thin q B ∧ q-10^17 ≤ (#T : ℤ) := by
  let A := gaps q B x \ gaps q B y
  have ha : A ⊆ thin q B := sdiff_subset.trans inter_subset_right
  have ne (z : X) (hz : z ∈ A) : z ≠ y ∧ B z ∩ B y ≠ ∅ := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    obtain ⟨hz,ht⟩ := mem_inter.mp h1
    have hn : z ≠ y := by
      intro he
      rw [he] at hz
      exact hxy (mem_miss.mp hz).2
    refine ⟨hn,?_⟩
    intro hh
    exact h2 (mem_inter.mpr ⟨mem_miss.mpr ⟨hn,by rwa [inter_comm]⟩,ht⟩)
  have h1 := d.a.short_common hn hxy
  have h2 := d.a.gap_pos hx
  have h3 := d.a.gap_pos hy
  have h4 := int_sub_card (gaps q B x) (gaps q B y)
  change (#A : ℤ) + _ = _ at h4
  have h5 := d.a.w.base
  refine ⟨A,?_,ha,by omega⟩
  intro u hu v hv huv
  by_contra hh
  have hsub (i : X) : gaps q B i ⊆ thin q B := inter_subset_right
  have := three_in (hsub u) (hsub v) (hsub y)
  have := d.a.short_common huv hh
  have := d.a.short_common (ne u hu).1 (ne u hu).2
  have := d.a.short_common (ne v hv).1 (ne v hv).2
  have := d.a.gap_pos (ha hu)
  have := d.a.gap_pos (ha hv)
  have := d.thin_lim
  omega
end Budget


end
end HMY
