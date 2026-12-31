module

public import HMY.CandTurnPrice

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


structure Retained (q e : ℤ) (A : Board X X) (J : Finset X) (C : Board X X) : Prop where
  rest : ∀ i ∉ J, C i = A i
  core : ∀ i ∈ J, C i ⊆ A i ∧ q+1-300000*e ≤ (#(C i):ℤ) ∧ (#(C i):ℤ) ≤ q+1 ∧
    tile (R A) (C i) (C i) ≤ 300001*e*q

lemma obtain_retained (h : ∀ i ∈ J, Localized q d A i) (he : Jump q r d e) :
    ∃ C, Retained q e A J C := by
  have hc (i : X) : ∃ T, (i ∉ J → T = A i) ∧ (i ∈ J → T ⊆ A i ∧
      q+1-300000*e ≤ (#T:ℤ) ∧ (#T:ℤ) ≤ q+1 ∧ tile (R A) T T ≤ 300001*e*q) := by
    by_cases hi : i ∈ J
    · obtain ⟨T,ht⟩ := (h i hi).keep he
      exact ⟨T,fun hn => (hn hi).elim,fun _ => ht⟩
    exact ⟨A i,fun _ => rfl,fun h => (hi h).elim⟩
  choose C hc using hc
  exact ⟨C,fun i => (hc i).1,fun i => (hc i).2⟩

def retain (A C : Board X X) := cull A (fun i => A i \ C i)

namespace Retained
variable (p : Retained q e A J C)
include p

lemma row_sub (i : X) : C i ⊆ A i := by
  by_cases h : i ∈ J
  · exact (p.core i h).1
  rw [p.rest i h]

lemma sub : Enlarge (retain A C) A := cull_sub _ _

lemma sub_row (i : X) : retain A C i ⊆ C i := by
  intro j hj
  obtain ⟨ha,hh,_⟩ := in_cull.mp hj
  exact by_contra fun h => hh (mem_sdiff.mpr ⟨ha,h⟩)

lemma almost_row (i : X) : (#(C i):ℤ) ≤ (#(retain A C i):ℤ) + #J := by
  apply cover_card
  intro j hj
  by_cases h : j ∈ J
  · exact Or.inr h
  refine Or.inl (in_cull.mpr ⟨p.row_sub i hj,fun h' => (mem_sdiff.mp h').2 hj,?_⟩)
  simp [p.rest j h]

lemma bill : loss A (retain A C) ≤ 2*(∑ i ∈ J, negW q A i)+600000*e*(#J:ℤ) := by
  let D : Board X X := fun i => A i \ C i
  have hv : marks D = ∑ i ∈ J, (#(D i):ℤ) := by
    symm
    apply sum_subset (subset_univ J)
    intro i _ hi
    simp [D,p.rest i hi]
  have h (i : X) (hi : i ∈ J) : (#(D i):ℤ) ≤ negW q A i + 300000*e := by
    have hm := card_sdiff_add_card_eq_card (p.row_sub i)
    have hl := (p.core i hi).2.1
    have hh := deg_f q A i
    unfold D negW
    omega
  have he := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  change loss A (cull A D) ≤ _
  linarith only [cull_cost A D,hv,he]

lemma small_turn (i : X) (hi : i ∈ J) :
    tile (R A) (retain A C i) (retain A C i) ≤ 300001*e*q :=
  (tile_mono (R_nn A) (p.sub_row i) (p.sub_row i)).trans (p.core i hi).2.2.2


lemma tiny_degrees (he : 1 ≤ e) (hs : 300000*e+(#J:ℤ) ≤ a₀)
    (hl : ∀ i ∉ J, negW q A i ≤ a₀) (hh : ∀ i, posW q A i ≤ e) (i : X) :
    gap q (retain A C) i ≤ a₀ := by
  have hu := p.almost_row i
  have h₁ := card_le_card (p.sub_row i)
  rw [gap,abs_le,f]
  by_cases hi : i ∈ J
  · obtain ⟨_,h₂,h₃,_⟩ := p.core i hi
    omega
  rw [p.rest i hi] at hu h₁
  have h₂ := hl i hi
  have h₃ := hh i
  unfold negW f at h₂
  unfold posW f at h₃
  omega

lemma rebalance (g : Candidate q A)
    (hr : Window q r e) (hj : (#J:ℤ) ≤ r) (hs : 10^7*r*e ≤ a₀) :
    (#(squares (retain A C)):ℤ) ≤ 4*(q+1-deficit q (retain A C))*q + a₀*q := by
  have ha : Framed q A univ J := ⟨firm g (subset_univ _)
    (by intro i hi; simp at hi),subset_univ _,fun _ _ => subset_univ _⟩
  have h₁ := ha.erase_centers (B:=retain A C) (cull_plain g.plain _) p.sub p.small_turn
  have h₂ := loss_marks p.sub
  have he : deficit q (retain A C) = deficit q A + loss A (retain A C) := by
    rw [deficit_eq,deficit_eq]; omega
  have h₃ := mul_le_mul_of_nonneg_right p.bill g.pos.le
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Int.natCast_nonneg _) hj 2) g.pos.le
  have h₅ := mul_le_mul_of_nonneg_left hj (mul_nonneg hr.dp.le g.pos.le)
  have h₆ := mul_le_mul_of_nonneg_left hj g.pos.le
  rw [he]
  linarith only [h₁,h₃,h₄,h₅,h₆,g.cycles,g.highF,mul_le_mul_of_nonneg_right hr.large g.pos.le,mul_le_mul_of_nonneg_right hs g.pos.le,
    mul_le_mul_of_nonneg_right hr.room₂ g.pos.le,
    mul_le_mul_of_nonneg_right hr.room₁ g.pos.le,
    mul_le_mul_of_nonneg_right hr.large (mul_nonneg hr.dp.le g.pos.le),
    mul_pos hr.dp g.pos]

end Retained

end Full

end
end HMY
