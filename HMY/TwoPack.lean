module

public import HMY.Augment

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def twin (B : Board X X) (S T : Finset X) :=
  addPoint (addPoint B S) ((T \ S).image some)

/-- The new entries of two rows share at most one column. -/
lemma two_holes (hs : dual B = B) (hn : ∀ i, 0 ≤ f q B i)
    (hc : Completes q B A) (ha : dual A = A) {i j : X} (hne : i ≠ j) :
    f q B i + f q B j ≤ (#(thin q B) : ℤ) + 1 := by
  have hsub (x : X) : A x \ B x ⊆ thin q B := by
    intro y hy
    obtain ⟨hp,hnp⟩ := mem_sdiff.mp hy
    rw [mem_thin]
    by_contra! h
    have h' := (sym_mem ha).mp hp
    rw [full_same hc.1 hc.2.2 (le_antisymm h (hn y))] at h'
    exact hnp ((sym_mem hs).mp h')
  have he (x : X) : f q B x = (#(A x \ B x) : ℤ) := by
    have ht := int_sub_card (A x) (B x)
    rw [inter_eq_right.mpr (hc.1 x)] at ht
    have hr := hc.2.2.1 x
    unfold f at hr ⊢
    omega
  have h := two_in (hsub i) (hsub j)
  have := (card_le_card (inter_subset_inter (show A i \ B i ⊆ A i from sdiff_subset)
    (show A j \ B j ⊆ A j from sdiff_subset))).trans (hc.2.1 i j hne)
  rw [he i,he j]
  omega

namespace Budget
variable (d : Budget q h G B) {S T : Finset X}
include d
lemma f_binary (i : X) : f q B i = (if i ∈ thin q B then 1 else 0) +
    (if i ∈ doubles q B then 1 else 0) := by
  have := d.a.lo i
  have := d.two_def i
  simp only [mem_thin,mem_doubles]
  split <;> split <;> omega

lemma twin_orig (u : TwoFamilies q B S T) (i : X) :
    f q (twin B S T) (some (some i)) = (if i ∈ doubles q B then 1 else 0) := by
  rw [twin,f_old,f_old,d.f_binary,← u.together]
  simp only [mem_image,Option.some.injEq,exists_eq_right,mem_sdiff,mem_union]
  by_cases ha : i ∈ S <;> by_cases hb : i ∈ T <;> simp [ha,hb]

lemma twin_size (u : TwoFamilies q B S T) : 2*q-1 ≤ (#S : ℤ) + #T := by
  let C := twin B S T
  let D := doubles q B
  have he : (#(T \ S) : ℤ) + #D = (#T : ℤ) := by
    have hv := int_sub_card T S
    rw [inter_comm,u.overlap] at hv
    exact hv
  have h₁ := u.fst.low
  have h₂ := u.fst.high
  have h₃ := u.snd.low
  have h₄ := u.snd.high
  have hs : dual C = C := point_sym (point_sym d.a.e.sym S) _
  have hf : Free C := point_free (point_free d.a.e.free d.a.e.sym u.fst.pack)
    (point_sym d.a.e.sym S) (second_packing B S u.snd.pack)
  have ha : f q C none = q+1-(#(T \ S) : ℤ) := by
    rw [show C = addPoint (addPoint B S) ((T \ S).image some) from rfl,f_new,
      card_image_of_injective _ (Option.some_injective _)]
  have hb : f q C (some none) = q+1-(#S : ℤ) := by
    simp [C,twin,f_old,f_new]
  have hn (z : Option (Option X)) : 0 ≤ f q C z := by
    rcases z with _|(_|i)
    · omega
    · omega
    · rw [show C = twin B S T from rfl,d.twin_orig u]
      split <;> omega
  have hd : (#D : ℤ) ≤ 10^16 := d.double_lim
  have hc : deficit q C ≤ 10^20 := by
    rw [show C = addPoint (addPoint B S) ((T \ S).image some) from rfl,def_new,def_new,
      card_image_of_injective _ (Option.some_injective _)]
    have := d.bound
    omega
  have ht := d.a.e.top
  have hl := d.base
  obtain ⟨hc',hs',_⟩ := complete_cost hs hf hn (card_new (card_new d.a.e.size)) d.a.w
    (by omega) (by omega) hc
  have hu := two_holes hs hn hc' hs' (show none ≠ some none by simp)
  have hsub : thin q C ⊆ insert none (insert (some none) (D.image fun i => some (some i))) := by
    rintro (_|(_|i)) hi
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [mem_thin,show C = twin B S T from rfl,d.twin_orig u] at hi
      have hm : i ∈ D := by
        unfold D
        split at hi
        next h => exact h
        next => omega
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem (fun i => some (some i)) hm))
  have hh := card_le_card hsub
  have hx := card_insert_le (none : Option (Option X))
    (insert (some none) (D.image fun i => some (some i)))
  have hy := card_insert_le (some none) (D.image fun i => some (some i))
  have := card_image_le (s := D) (f := fun i => some (some i))
  omega

lemma only_one : Packing B (thin q B) := by
  by_contra hh
  obtain ⟨S,T,u⟩ := d.two_packs hh
  have ha := d.twin_size u
  have he := card_union_add_card_inter S T
  rw [u.together,u.overlap] at he
  have := d.total_count
  have := d.bound
  omega
end Budget


end
end HMY
