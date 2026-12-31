module

public import HMY.Completion

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


section Counts
omit [Fintype X] [Fintype Y] in
lemma isum_lo {s : Finset X} {w : X → ℤ} {a : ℤ} (hs : ∀ x ∈ s, a ≤ w x) :
    (#s : ℤ) * a ≤ ∑ x ∈ s, w x := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hs

omit [Fintype X] [Fintype Y] in
lemma isum_hi {s : Finset X} {w : X → ℤ} {a : ℤ} (hs : ∀ x ∈ s, w x ≤ a) :
    ∑ x ∈ s, w x ≤ (#s : ℤ) * a := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hs

omit [Fintype X] in
lemma weight_mono {s t : Finset X} {w : X → ℤ} (hw : ∀ x, 0 ≤ w x) (hs : s ⊆ t) :
    ∑ x ∈ s, w x ≤ ∑ x ∈ t, w x :=
  sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hw x

lemma weight_total {w : X → ℤ} (hw : ∀ x, 0 ≤ w x) (s : Finset X) :
    ∑ x ∈ s, w x ≤ ∑ x, w x := weight_mono hw (subset_univ _)

lemma cost_of_set {s : Finset X} {w : X → ℤ} {a : ℤ}
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x ∈ s, a ≤ w x) :
    (#s : ℤ) * a ≤ ∑ x, w x :=
  (isum_lo hs).trans (weight_total hw s)

omit [Fintype X] [Fintype Y] in
lemma weight_union {w : Y → ℤ} (hw : ∀ y, 0 ≤ w y) (U : X → Finset Y) (s : Finset X) :
    ∑ y ∈ s.biUnion U, w y ≤ ∑ x ∈ s, ∑ y ∈ U x, w y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [biUnion_insert, sum_insert hx]
    have h := sum_union_inter (s₁ := U x) (s₂ := s.biUnion U) (f := w)
    have hn := sum_nonneg (s := U x ∩ s.biUnion U) (f := w) (fun y _ => hw y)
    omega

omit [Fintype X] [Fintype Y] in
lemma weight_overlap {w : Y → ℤ} (hw : ∀ y, 0 ≤ w y) (U : X → Finset Y)
    (s : Finset X) {b : ℤ} (hb : 0 ≤ b)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ y ∈ U i ∩ U j, w y ≤ b) :
    ∑ x ∈ s, ∑ y ∈ U x, w y ≤ (∑ y ∈ s.biUnion U, w y) + (#s : ℤ)^2 * b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh := ih fun x hx y hy => hp x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have he : ∑ y ∈ U i ∩ s.biUnion U, w y ≤ (#s : ℤ) * b := by
      rw [inter_biUnion]
      exact (weight_union hw _ s).trans (isum_hi fun j hj =>
        hp i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj)))
    have ht := sum_union_inter (s₁ := U i) (s₂ := s.biUnion U) (f := w)
    rw [biUnion_insert, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hn : 0 ≤ (#s : ℤ) * b := by positivity
    linarith

omit [Fintype X] [Fintype Y] in
lemma overlap (U : X → Finset Y) (s : Finset X) {b : ℤ} (hb : 0 ≤ b)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (#(U i ∩ U j) : ℤ) ≤ b) :
    ∑ x ∈ s, (#(U x) : ℤ) ≤ (#(s.biUnion U) : ℤ) + (#s : ℤ)^2 * b := by
  have he := weight_overlap (w := fun _ => 1) (by simp) U s hb
    (by simpa using hp)
  simpa using he

omit [Fintype X] [Fintype Y] in
lemma overlap_in {a b : ℤ} (U : X → Finset Y) (s : Finset X) (t : Finset Y)
    (hb : 0 ≤ b) (hs : ∀ i ∈ s, a ≤ (#(U i) : ℤ)) (ht : ∀ i ∈ s, U i ⊆ t)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (#(U i ∩ U j) : ℤ) ≤ b) :
    (#s : ℤ) * a ≤ (#t : ℤ) + (#s : ℤ)^2 * b := by
  have hu : s.biUnion U ⊆ t := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hz
    exact ht x hx he
  exact (isum_lo hs).trans ((overlap U s hb hp).trans
    (add_le_add_left (Int.ofNat_le.mpr (card_le_card hu)) _))

omit [Fintype X] in
lemma two_in {u v t : Finset X} (hu : u ⊆ t) (hv : v ⊆ t) :
    (#u : ℤ) + #v ≤ (#t : ℤ) + #(u ∩ v) := by
  have := card_le_card (union_subset hu hv)
  have := card_union_add_card_inter u v
  omega

omit [Fintype X] in
lemma cut_bound (a b : Finset X) : (#a : ℤ) ≤ (#(a \ b) : ℤ) + #b := by
  have := card_sdiff_add_card_inter a b
  have := card_le_card (inter_subset_right (s₁ := a) (s₂ := b))
  omega

omit [Fintype X] in
lemma cover_card {s a b : Finset X} (hs : ∀ x ∈ s, x ∈ a ∨ x ∈ b) :
    (#s : ℤ) ≤ (#a : ℤ) + #b := by
  have : s ⊆ a ∪ b := fun x hx => mem_union.mpr (hs x hx)
  have := card_le_card this
  have := card_union_le a b
  omega

omit [Fintype X] in
lemma pick_subset {s : Finset X} {a : ℤ} (ha : 0 ≤ a) (hs : a ≤ (#s : ℤ)) :
    ∃ t ⊆ s, (#t : ℤ) = a := by
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq (s := s) (n := a.toNat) (by omega)
  exact ⟨t,ht,by omega⟩
end Counts

def load (B : Board X Y) (w : Y → ℤ) (i : X) : ℤ := ∑ x ∈ B i, w x

lemma load_sum (B : Board X Y) (w : Y → ℤ) (s : Finset X) :
    ∑ i ∈ s, load B w i = ∑ x, w x * (#(dual B x ∩ s) : ℤ) := by
  simp_rw [card_inter_sum, mem_dual, mul_sum]
  rw [sum_comm (s := univ)]
  simp [load, mul_ite, sum_ite_mem]

lemma load_all (B : Board X Y) (w : Y → ℤ) :
    ∑ i, load B w i = ∑ x, w x * (#(dual B x) : ℤ) := by
  simpa using load_sum B w univ

lemma load_swap (B : Board X Y) (w : Y → ℤ) (u : X → ℤ) :
    ∑ i, u i * load B w i = ∑ x, w x * load (dual B) u x := by
  have eq (i : X) : u i * load B w i = ∑ x, if x ∈ B i then u i * w x else 0 := by
    simp [load, mul_sum, sum_ite_mem]
  simp_rw [eq]
  rw [sum_comm]
  simp [load, dual, mul_sum, sum_filter, mul_comm]

lemma mass_ineq (hB : Free B) {w : Y → ℤ} (hw : ∀ x, 0 ≤ w x) (x : Y) :
    ∑ i ∈ dual B x, (load B w i - w x) ≤ ∑ y, w y := by
  rw [sum_sub_distrib, load_sum, sum_const, nsmul_eq_mul]
  have step (y : Y) (_ : y ∈ univ) :
      w y * (#(dual B y ∩ dual B x) : ℤ) ≤
        w y + if y = x then (#(dual B x) : ℤ)*w x else 0 := by
    by_cases hy : y = x
    · subst y
      simp only [inter_self, ite_true]
      nlinarith [hw x]
    · rw [ite_eq_right hy, add_zero]
      have := hB.dual_free y x hy
      nlinarith [hw y, show (#(dual B y ∩ dual B x) : ℤ) ≤ 1 by omega]
  have he := sum_le_sum step
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at he
  omega

lemma load_square (hB : Free B) {w : Y → ℤ} (hw : ∀ x, 0 ≤ w x)
    {D : ℤ} (hd : ∀ x, (#(dual B x) : ℤ) ≤ D) :
    ∑ i, (load B w i)^2 ≤ D*(∑ x, (w x)^2)+(∑ x, w x)^2 := by
  simp_rw [sq]
  rw [load_swap B w (load B w), mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hm := mass_ineq hB hw x
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hm
  have ha : load (dual B) (load B w) x ≤ D*w x + ∑ y, w y := by
    change ∑ i ∈ dual B x, load B w i ≤ _
    have := mul_le_mul_of_nonneg_right (hd x) (hw x)
    omega
  have hh := mul_le_mul_of_nonneg_left ha (hw x)
  linarith


end
end HMY
