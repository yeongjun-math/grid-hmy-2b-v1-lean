module

public import HMY.CandRetain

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


/-- A graph after the largest negative deficits have been removed. -/
structure Reduced (q d : ℤ) (A : Board X X) (S : Finset X) : Prop where
  plain : Plain A
  large : 10^210 ≤ q
  even : 2 ∣ q
  order : (Fintype.card X:ℤ) = q^2+q+1
  low : 1 ≤ deficit q A
  highF : deficit q A ≤ 2*q
  cycles_max : (#(squares A):ℤ) ≤ 4*q^2+4*q
  cycles : (#(squares A):ℤ) ≤ 4*(q+1-deficit q A)*q + d*q
  reg : defects q A ⊆ S
  clean : uniqueOn A (univ \ S)
  gap_total : gaps q A ≤ 204*q
  cap : ∀ i, gap q A i ≤ d
  tax_low : wt (tax A) ≤ d^2

lemma Reduced.widen (p : Reduced q d A S) (hs : S ⊆ T) : Reduced q d A T :=
  { p with reg := p.reg.trans hs, clean := p.clean.restrict (sdiff_subset_sdiff (Subset.refl _) hs) }

lemma gaps_sub (h : Enlarge B A) (q : ℤ) :
    gaps q B ≤ gaps q A + loss A B := by
  have hh (i : X) (_ : i ∈ univ) :
      gap q B i ≤ gap q A i + ((#(A i):ℤ) - #(B i)) := by
    have := card_le_card (h i)
    rw [gap,gap,f,f,abs_eq_max_neg,abs_eq_max_neg]
    omega
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_sub_distrib,← marks,← marks,loss_marks h] at he
  exact he

lemma sub_def (h : Enlarge B A) (q : ℤ) :
    deficit q B = deficit q A + loss A B := by
  rw [deficit_eq,deficit_eq]
  have := loss_marks h
  omega

lemma Candidate.protection (p : Candidate q A) (h : Covered (R A) (r*q)) :
    ∃ S, Protected q A S ∧ (#S:ℤ) ≤ (r+202)*q := by
  obtain ⟨T,ht,hh⟩ := h
  refine ⟨T ∪ defects q A,firm p subset_union_right ?_,?_⟩
  · intro i hi j hj
    exact hh i (fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h))
      j (fun h => (mem_sdiff.mp hj).2 (mem_union_left _ h))
  have h₁ := Int.ofNat_le.mpr (card_union_le T (defects q A))
  rw [Nat.cast_add] at h₁
  linarith only [h₁,ht,p.gap_places]

lemma Protected.reduce (p : Protected q A S)
    (h : Enlarge B A) (b : Plain B) (hd : d ≤ q)
    (hb : (#(squares B):ℤ) ≤ 4*(q+1-deficit q B)*q + d*q)
    (hg : ∀ i, gap q B i ≤ d) (ht : wt (tax B) ≤ d^2) :
    ∃ T, Reduced q d B T ∧ (#T:ℤ) ≤ (#S:ℤ) + 204*q := by
  have hh : deficit q B ≤ 2*q := by
    apply (mul_le_mul_iff_left₀ p.pos).mp
    linarith only [hb,Int.natCast_nonneg (#(squares B)),mul_le_mul_of_nonneg_right hd p.pos.le,
      mul_le_mul_of_nonneg_right (show 2 ≤ q by have := p.large; omega) p.pos.le,p.pos]
  have hl := sub_def h q
  have hm : gaps q B ≤ 204*q := by
    linarith only [gaps_sub h q,hl,hh,p.gap_total,p.low]
  have hc : (#(squares B):ℤ) ≤ 4*q^2+4*q := by
    linarith only [Int.ofNat_le.mpr (card_le_card (square_sub h)),p.cycles_max,p.pos]
  refine ⟨S ∪ defects q B,⟨b,p.large,p.even,p.order,?_,hh,hc,hb,subset_union_right,?_,hm,hg,ht⟩,?_⟩
  · linarith only [p.low,hl,loss_nn A B]
  · exact (sub_unique h p.clean).restrict (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have h₁ := Int.ofNat_le.mpr (card_union_le S (defects q B))
  rw [Nat.cast_add] at h₁
  linarith only [h₁,hm,defect_count q B]

end Full

end
end HMY
