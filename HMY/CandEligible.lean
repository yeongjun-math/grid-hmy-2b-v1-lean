module

public import HMY.CandInside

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

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma group_test (hj : j ∈ eligible q A S i) :
    groups A S i ≤ (∑ x ∈ A i ∩ clean A S, line A j (mate A x)) +
      2*row (back A (U A)) j := by
  obtain ⟨he,hh⟩ := mem_filter.mp hj
  obtain ⟨ha,hc⟩ := mem_inter.mp he
  have ht : 1 ≤ 1 + f q A j - U A i j := by
    have h := (p.club_terms hc).2.2
    have := ind_le (coreSet q A S) j
    have := unit_U A i j
    omega
  have hu := isum_lo (s:=bunch A S i) (fun x hx => ht.trans
    (p.hub_force hx (club_in hc) ha))
  rw [mul_one,sum_add_distrib] at hu
  have hs : bunch A S i ⊆ A i ∩ clean A S := fun x hx =>
    mem_inter.mpr ⟨p.group_adj hx,(mem_filter.mp hx).1⟩
  have hz := weight_mono (fun x => line_nn A j (mate A x)) hs
  unfold groups
  linarith only [hu,hz,p.loss_weight i j]

lemma eligible_cap (hi : i ∈ club q A S) : #(eligible q A S i) ≤ 1 := by
  apply card_le_one.mpr
  intro j hj l hl
  by_contra hn
  have hj' := (mem_inter.mp (mem_filter.mp hj).1).2
  have hl' := (mem_inter.mp (mem_filter.mp hl).1).2
  linarith only [p.group_test hj,p.group_test hl,p.mate_intersection hn i,
    p.group_tight (club_major hi),(p.club_terms hi).1,(p.club_terms hj').2.1,
    (p.club_terms hl').2.1,p.large]

lemma trace_H :
    tile (line A) (club q A S \ coreSet q A S) (club q A S) ≤ (#(club q A S):ℤ) := by
  rw [tile_flip (line_sym p.plain)]
  apply le_trans _ (le_of_eq (mul_one (#(club q A S):ℤ)))
  apply isum_hi
  intro i hi
  rw [stripe_line,touch]
  have hs : A i ∩ (club q A S \ coreSet q A S) ⊆ eligible q A S i := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_inter.mp hj
    obtain ⟨hc,hd⟩ := mem_sdiff.mp hb
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hc⟩,Or.inl ?_⟩
    simpa [ind,hd] using (p.club_terms hc).2.2
  have := (card_le_card hs).trans (p.eligible_cap hi)
  omega

lemma trace_P (ht : T ⊆ club q A S) :
    tile (line A) T T ≤ tile (U A) T T + (#T:ℤ) := by
  have hh (i : X) (hi : i ∈ T) : stripe (line A) T i ≤ stripe (U A) T i + 1 := by
    have he (j : X) (hj : j ∈ T) : line A i j ≤ U A i j + ind (eligible q A S i) j := by
      have hu := U_nn A i j
      have hn := ind_nn (eligible q A S i) j
      by_cases ha : j ∈ A i
      · rw [line_on ha]
        by_cases hb : U A i j = 0
        · have hm : j ∈ eligible q A S i :=
            mem_filter.mpr ⟨mem_inter.mpr ⟨ha,ht hj⟩,Or.inr hb⟩
          simp [ind,hm,hb]
        omega
      rw [line_off ha]
      omega
    have hu := sum_le_sum he
    rw [sum_add_distrib] at hu
    have hm := weight_total (ind_nn (eligible q A S i)) T
    rw [sum_ind] at hm
    have := p.eligible_cap (ht hi)
    unfold stripe
    omega
  have ht := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht

end Refined

end Full

end
end HMY
