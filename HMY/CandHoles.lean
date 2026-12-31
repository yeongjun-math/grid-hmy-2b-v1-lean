module

public import HMY.CandCut

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Full
open Removal Lift
open Twin (Wt)
variable {C H Q : Board X X} {s i j k l m u v w x y z a b t : X}
variable {D E F M P V : Wt X} {T S L J B₀ : Finset X}
variable {d e r n b₀ a₀ c₀ : ℤ} {Z I K S₀ T₀ L₀ W₁ : Finset X}
set_option exponentiation.threshold 10000

namespace Holes
variable (p : Holes q A S)
include p

lemma hollow (hi : i ∈ univ \ S) : stripe (U A) (univ \ S) i = 0 :=
  sum_eq_zero (fun _ hj => p.clear i hi _ hj)

lemma miss_eq (hi : i ∈ univ \ S) : stripe (U A) S i = (#(miss A i):ℤ) := by
  have hh := stripe_cut (U A) S i
  rwa [p.hollow hi,zero_add,hole_row] at hh

lemma no_hole : tile (U A) (univ \ S) (univ \ S) = 0 :=
  sum_eq_zero (fun _ hi => p.hollow hi)

lemma holes_part : wt (U A) = 2*tile (U A) (univ \ S) S + tile (U A) S S := by
  rw [wt_partition (U_sym A) S,p.no_hole,tile_flip (U_sym A) S,zero_add]

lemma r_part :
    wt (R A) = tile (R A) (univ \ S) (univ \ S) + 2*tile (R A) (univ \ S) S + tile (R A) S S := by
  rw [wt_partition (R_sym A) S,tile_flip (R_sym A) S]

lemma balance_out :
    tile (U A) (univ \ S) S = tile (R A) (univ \ S) (univ \ S) +
      tile (R A) (univ \ S) S + (q+1)*deficit q A - surplus q A S := by
  have h₁ := tile_split (U A) (univ \ S) S
  rw [p.no_hole,zero_add] at h₁
  have h₂ := tile_split (R A) (univ \ S) S
  change _ = tile (U A) (univ \ S) univ at h₁
  change _ = tile (R A) (univ \ S) univ at h₂
  rw [h₁,h₂,p.aggregate]

lemma inner_bound : tile (R A) (univ \ S) (univ \ S) ≤ (#(univ \ S):ℤ) := by
  simpa [tile,stripe] using isum_hi p.thin

lemma forced (hi : i ∈ far A (R A) (univ \ S)) :
    1 ≤ stripe (front A (both A)) S i := by
  have hu : ∀ j ∈ univ \ S, j ∈ A i → U A i j = 0 :=
    fun j hj _ => p.clear i (far_mem hi) j hj
  have hr := (p.thin.far_val (Or.inl rfl) hi).2
  obtain ⟨j,hj,he⟩ := p.odd_pair (p.complete (far_mem hi))
  have hs : j ∈ S := by
    by_contra hn
    have hh : j ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hn⟩
    rw [hr j hh hj,hu j hh hj] at he
    omega
  have h₁ := R_nn A i j
  have h₂ := U_nn A i j
  apply le_trans _ (stripe_single (front_nn A (both_nn A)) hs i)
  rw [front_on hj,both,Pi.add_apply,Pi.add_apply]
  omega

lemma charge :
    (#(far A (R A) (univ \ S)):ℤ) + tile (back A (U A)) (univ \ S) S ≤
      tile (U A) (univ \ S) S + tile (R A) (univ \ S) S := by
  have h := isum_lo (s:=far A (R A) (univ \ S)) fun i hi => p.forced hi
  rw [mul_one] at h
  have he := h.trans (tile_mono (front_nn A (both_nn A))
    (show far A (R A) (univ \ S) ⊆ univ \ S from filter_subset _ _) (Subset.refl S))
  rw [both,front_add,tile_add] at he
  rw [back_sub]
  linarith only [he,tile_front_le (R_nn A) A (univ \ S) S]

end Holes

end Full

end
end HMY
