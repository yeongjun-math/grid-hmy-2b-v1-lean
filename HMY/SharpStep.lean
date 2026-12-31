module

public import HMY.EdgeLoss

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {Q D : Board X X} {T : Finset X} {s : ℤ} {x y z : X}

/-- The properties of a least-deletion counterexample to the sharp bound. -/
structure SharpStep (Q A : Board X X) (T : Finset X) (s : ℤ) : Prop where
  u : Attachment Q A T s
  large : 3 ≤ s
  inside : ClosedIn Q A T
  high : ∀ i j, j ∈ removed Q A i → s ≤ touch A T i + touch A T j
  bad : toll A T < pairs (s-1)

namespace SharpStep
variable (d : SharpStep Q A T s)
include d

lemma cap (i : X) : touch A T i ≤ s-2 := by
  by_contra! hh
  have := d.large
  have h := pairs_mono (a:=s-1) (b:=touch A T i) (by omega) (by omega)
  exact d.bad.not_ge (h.trans (toll_floor A T i))

lemma endpoints (hy : y ∈ removed Q A x) : x ∈ T ∧ y ∈ T :=
  d.inside.both d.u.g d.u.a (mem_removed.mp hy).1 (mem_removed.mp hy).2

lemma single_edge (hy : y ∈ removed Q A x) :
    s^2-2*s ≤ 2*(pairs (touch A T x)+pairs (touch A T y)) := by
  have hh := d.high x y hy
  have := d.large
  have := mul_nonneg (show 0 ≤ touch A T x+touch A T y-s by omega)
    (show 0 ≤ touch A T x+touch A T y+s-2 by omega)
  unfold pairs
  nlinarith [sq_nonneg (touch A T x-touch A T y)]

lemma overlap {u v : X} (hy : y ∈ removed Q A x) (hv : v ∈ removed Q A u)
    (hu : u ≠ x) (hvx : v ≠ x) : u=y ∨ v=y := by
  by_contra! hh
  have hn := removed_simple d.u.g d.u.a
  have h₁ := (hn.ne hy).symm
  have h₂ := (hn.ne hv).symm
  have ht := weight_total (w:=fun i => pairs (touch A T i)) (fun _ => pairs_nn _) {u,v,x,y}
  rw [sum_insert (by simp [h₂,hu,hh.1]),sum_insert (by simp [hvx,hh.2]),
    sum_insert (by simpa using h₁),sum_singleton,← toll] at ht
  have hb := d.bad
  rw [pairs] at hb
  have := d.large
  linarith [d.single_edge hy,d.single_edge hv]

lemma only_pair (hy : y ∈ removed Q A x) (hz : z ∈ removed Q A x) (hne : y ≠ z)
    {i j : X} (h : j ∈ mute (removed Q A) x i) :
    (i=y ∧ j=z) ∨ (i=z ∧ j=y) := by
  obtain ⟨h,hi,hj⟩ := mem_mute.mp h
  have := d.overlap hy h hi hj
  have := d.overlap hz h hi hj
  grind

lemma rest (hy : y ∈ removed Q A x) (hz : z ∈ removed Q A x) (hne : y ≠ z) :
    (#T:ℤ)-s ≤ #(removed Q A x) + (if z ∈ removed Q A y then (1:ℤ) else 0) := by
  let D := removed Q A
  have g := removed_simple d.u.g d.u.a
  have hm : marks (mute D x) = 2*((#T:ℤ)-s) - 2*(#(D x):ℤ) := by
    rw [mute_count g,removed_count d.u.en,d.u.balance]
  have hD : sheet (mute D x) ⊆ {(y,z),(z,y)} := by
    rintro ⟨i,j⟩ hh
    simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using
      d.only_pair hy hz hne (mem_sheet.mp hh)
  rw [← sheet_card] at hm
  change _ ≤ (#(D x):ℤ) + (if z ∈ D y then (1:ℤ) else 0)
  split
  next =>
    have := card_le_card hD
    rw [card_insert_of_notMem (by simp [hne]),card_singleton] at this
    omega
  next hn =>
    have he : sheet (mute D x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ hh
      have hv : j ∈ D i := (mem_mute.mp (mem_sheet.mp hh)).1
      rcases d.only_pair hy hz hne (mem_sheet.mp hh) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hn hv
      · exact hn (g.flip hv)
    rw [he,card_empty] at hm
    omega

lemma old_overlap (hy : y ∈ removed Q A x) :
    #(A y ∩ T ∩ (Q x ∩ T)) ≤ 1 := by
  apply (card_le_card (inter_subset_inter (show A y ∩ T ⊆ Q y from
    (show A y ∩ T ⊆ A y from inter_subset_left).trans (d.u.en _))
    (show Q x ∩ T ⊆ Q x from inter_subset_left))).trans
  exact d.u.g.free _ _ (d.u.g.ne (mem_removed.mp hy).1)

lemma triangle_zero (hy : y ∈ removed Q A x) (hz : z ∈ removed Q A x)
    (he : z ∈ removed Q A y) :
    A y ∩ T ∩ (Q x ∩ T) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  have h := (mem_inter.mp h₁).1
  have eq := d.u.g.free.rect (d.u.g.ne (mem_removed.mp hy).1)
    (d.u.en _ h) (mem_removed.mp he).1 (mem_inter.mp h₂).1 (mem_removed.mp hz).1
  exact (mem_removed.mp he).2 (eq ▸ h)
end SharpStep



namespace SharpStep
variable (d : SharpStep Q A T s)
include d

lemma one (hy : y ∈ removed Q A x) (hz : z ∈ removed Q A x) : y=z := by
  by_contra hne
  have g := d.u.g
  have a := d.u.a
  have hx := (d.endpoints hy).1
  have ny := (mem_removed.mp hy).2
  have nz := (mem_removed.mp hz).2
  have dj : Disjoint (A y ∩ T) (A z ∩ T) := by
    apply disjoint_left.mpr
    intro i hi hj
    have he := g.free.rect hne (d.u.en _ (mem_inter.mp hi).1)
      (g.flip (mem_removed.mp hy).1) (d.u.en _ (mem_inter.mp hj).1)
      (g.flip (mem_removed.mp hz).1)
    exact ny (a.flip (he ▸ (mem_inter.mp hi).1))
  have sub₁ : (A y ∩ T) ∪ (A z ∩ T) ⊆ T.erase x := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_erase.mpr ⟨fun e => ny (a.flip (e ▸ (mem_inter.mp h).1)),(mem_inter.mp h).2⟩
    · exact mem_erase.mpr ⟨fun e => nz (a.flip (e ▸ (mem_inter.mp h).1)),(mem_inter.mp h).2⟩
  have sub₂ : Q x ∩ T ⊆ T.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨g.ne (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  have hu := two_in sub₁ sub₂
  rw [card_union_of_disjoint dj,Nat.cast_add,union_inter_distrib_right] at hu
  have hv := card_union_le (A y ∩ T ∩ (Q x ∩ T)) (A z ∩ T ∩ (Q x ∩ T))
  have hd := degree_rest d.u.en d.inside g a x
  have := d.high x y hy
  have := d.high x z hz
  have := d.cap x
  have := card_erase_add_one hx
  have hr := d.rest hy hz hne
  unfold touch at *
  split at hr
  next hm =>
    have he := (removed_simple g a).flip hm
    rw [d.triangle_zero hy hz hm,d.triangle_zero hz hy he,union_empty,card_empty] at hu
    omega
  next =>
    have := d.old_overlap hy
    have := d.old_overlap hz
    omega

lemma sole (hy : y ∈ removed Q A x) : relink A x y = Q := by
  funext i
  apply Subset.antisymm (relink_sub d.u.g d.u.en (mem_removed.mp hy).1 _)
  intro j hij
  rw [mem_relink]
  by_cases hh : j ∈ A i
  · exact Or.inl hh
  right
  have h : j ∈ removed Q A i := mem_removed.mpr ⟨hij,hh⟩
  have a := removed_simple d.u.g d.u.a
  by_cases hi : i=x
  · subst i; exact Or.inl ⟨rfl,d.one h hy⟩
  by_cases hj : j=x
  · subst j; exact Or.inr ⟨d.one (a.flip h) hy,rfl⟩
  rcases d.overlap hy h hi hj with e|e
  · subst i; exact False.elim (hj (d.one h (a.flip hy)))
  · subst j; exact False.elim (hi (d.one (a.flip h) (a.flip hy)))

lemma single_size (hy : y ∈ removed Q A x) : (#T:ℤ) = s+1 := by
  have he := relink_count d.u.a ((removed_simple d.u.g d.u.a).ne hy).symm (mem_removed.mp hy).2
  rw [d.sole hy] at he
  have := d.u.balance
  omega
end SharpStep


end
end HMY
