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


variable {Q : Board X X} {U T : Finset X} {s : ℤ}

/-- A convenient sparse induced-edge estimate. Every pair of induced
degrees sums to at most |U|+1. -/
lemma twice_degrees (g : Simple Q) (hu : U.Nonempty) :
    2*incSum Q U U ≤ ((#U:ℤ)-1)*((#U:ℤ)+1)+2*(#U:ℤ) := by
  obtain ⟨x,hx,hm⟩ := exists_max_image U (touch Q U) hu
  have he (y : X) (hy : y ∈ U.erase x) : 2*touch Q U y ≤ (#U:ℤ)+1 := by
    have := hm y (mem_erase.mp hy).2
    have := two_in (show Q x ∩ U ⊆ U from inter_subset_right)
      (show Q y ∩ U ⊆ U from inter_subset_right)
    have := (card_le_card (inter_subset_inter (show Q x ∩ U ⊆ Q x from inter_subset_left)
      (show Q y ∩ U ⊆ Q y from inter_subset_left))).trans (g.free x y (mem_erase.mp hy).1.symm)
    unfold touch at *
    omega
  have hh := isum_hi he
  rw [← mul_sum] at hh
  have hc : (#(U.erase x):ℤ) = (#U:ℤ)-1 := by have := card_erase_add_one hx; omega
  rw [hc] at hh
  have h₁ := sum_erase_add U (touch Q U) hx
  have h₂ : touch Q U x ≤ (#U:ℤ) := Int.ofNat_le.mpr (card_le_card inter_subset_right)
  unfold incSum
  omega

def DiamTwo (Q : Board X X) :=
  ∀ i j, i ≠ j → j ∉ Q i → (Q i ∩ Q j).Nonempty

lemma few_absent (g : Simple Q) (p : DiamTwo Q) (hu : U.Nonempty) :
    (#U:ℤ)^2 - 4*(#U:ℤ)+1 ≤ 2*toll Q U := by
  have he : incSum (miss Q) U U ≤ incSum Q U U := by
    apply sum_le_sum
    intro i _
    apply Int.ofNat_le.mpr
    apply card_le_card
    apply inter_subset_inter _ (Subset.refl _)
    intro j h
    obtain ⟨hn,h⟩ := mem_miss.mp h
    by_contra hh
    exact (ne_empty_iff_nonempty.mpr (p i j hn.symm hh)) h
  rw [witness_count g.free g.sym,pairs]
  linarith [twice_degrees g hu]

lemma big_touch {a s : ℤ} (hs : 1000 ≤ s) (ha : s ≤ 10*a) :
    9*s^2 ≤ 1000*pairs a := by
  unfold pairs
  have := mul_nonneg (show 0 ≤ 10*a-s by omega) (show 0 ≤ 10*a+s by omega)
  have := mul_nonneg (show 0 ≤ a-10 by omega) (show 0 ≤ a by omega)
  nlinarith

theorem coarse_attachment (p : DiamTwo Q) (u : Attachment Q A T s) (hs : 1000 ≤ s) :
    s^2 ≤ 4*toll A T := by
  apply attachment_induction (c:=4) (k:=1000) (F:=fun r => r^2) (by decide)
    (fun r h => by nlinarith) _ u hs
  intro B U r a hr _ step
  by_contra! hn
  let C := univ.filter fun i => r ≤ 10*touch B U i
  have hc (x y : X) (hxy : y ∈ Q x) (h : y ∉ B x) : x ∈ C ∨ y ∈ C := by
    have := step x y hxy h
    simp only [C,mem_filter,mem_univ,true_and]
    ring_nf at this
    omega
  have hl : (#C:ℤ) * (9*r^2) ≤ 1000*toll B U := by
    unfold toll
    rw [mul_sum]
    exact cost_of_set (fun i => mul_nonneg (by decide) (pairs_nn _)) fun i hi =>
      big_touch hr (mem_filter.mp hi).2
  have hcard : (#C:ℤ) ≤ 28 := by
    by_contra! hh
    have hz := mul_le_mul_of_nonneg_right (show 29 ≤ (#C:ℤ) by omega) (sq_nonneg r)
    nlinarith
  obtain ⟨V,hv,hV,he⟩ := intact a C hc
  have hocc := few_absent a.g p (show V.Nonempty from card_pos.mp (by omega))
  rw [he] at hocc
  have ht := toll_mono (show Enlarge B B from fun _ => Subset.refl _) hv
  have hm := mul_nonneg (show 0 ≤ 6*(#V:ℤ)-5*r by omega) (show 0 ≤ 6*(#V:ℤ)+5*r-24 by omega)
  nlinarith


end
end HMY
