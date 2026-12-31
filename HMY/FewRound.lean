module

public import HMY.FewTransport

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
variable {e : ℤ}
set_option exponentiation.threshold 10000

def link (q : ℤ) (A : Board X X) : Board X X :=
  fun i => (defects q A).filter fun j => i ∈ defects q A ∧ q ≤ 2*meetMiss A i j

namespace Few
variable (p : Few q e A)
include p


lemma stripe (i : X) : ∑ j ∈ defects q A, meetMiss A j i ≤ (#(miss A i):ℤ) + 36*e := by
  let V := fun j => A j ∩ miss A i
  have he := p.base
  have h := overlap V (defects q A) (show 0 ≤ 4*e by omega) (by
    intro x _ y _ h
    exact le_trans (Int.ofNat_le.mpr (card_le_card
      (inter_subset_inter (inter_subset_left (s₂:=miss A i)) inter_subset_left)))
      (p.pair_bound h))
  have h₁ : (defects q A).biUnion V ⊆ miss A i := by
    intro x hx
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hh).2
  have h₂ : ((#(defects q A):ℤ))^2 ≤ 9 := by
    nlinarith only [mul_self_le_mul_self (Int.natCast_nonneg _) p.few]
  change ∑ j ∈ defects q A, (#(V j):ℤ) ≤ _
  linarith only [h,Int.ofNat_le.mpr (card_le_card h₁),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ e by omega)]

lemma loss (i : X) (hj : j ∈ defects q A) :
    (q+1 - meetMiss A i j) * meetMiss A j i ≤ 300*e*q := by
  have h := single_le_sum (s:=defects q A)
    (f:=fun j => (q+1 - meetMiss A i j) * meetMiss A j i)
    (fun x _ => mul_nonneg (sub_nonneg.mpr (p.meet_le i x)) (nonneg _ _ _)) hj
  simp_rw [sub_mul] at h
  rw [sum_sub_distrib,← mul_sum] at h
  have hq := p.pos
  have he := p.base
  linarith only [h,p.lower i,p.miss_le i,
    mul_le_mul_of_nonneg_left (p.stripe i) (show 0 ≤ q+1 by omega),
    mul_le_mul_of_nonneg_right he hq.le,mul_le_mul_of_nonneg_left
      (show 1 ≤ q by omega) (show 0 ≤ e by omega)]

lemma high (hi : i ∈ defects q A) (h : q ≤ 2*meetMiss A i j) :
    q+1 - 600*e ≤ meetMiss A j i := by
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [p.loss j hi,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (p.meet_le j i))]

lemma connects (h : j ∈ link q A i) : i ∈ defects q A ∧ j ∈ defects q A ∧
    q ≤ 2*meetMiss A i j ∧ q ≤ 2*meetMiss A j i := by
  obtain ⟨hj,hi,hg⟩ := mem_filter.mp h
  have := p.high hi hg
  exact ⟨hi,hj,hg,by have := p.small_q; have := p.base;omega⟩

lemma symmetric : dual (link q A) = link q A := by
  ext i j
  rw [mem_dual]
  constructor
  · intro h
    obtain ⟨hj,hi,_,hh⟩ := p.connects h
    exact mem_filter.mpr ⟨hj,hi,hh⟩
  · intro h
    obtain ⟨hi,hj,_,hh⟩ := p.connects h
    exact mem_filter.mpr ⟨hi,hj,hh⟩

lemma rounded (h : j ∈ link q A i) : q+1-600*e ≤ meetMiss A i j := by
  obtain ⟨_,hj,_,hh⟩ := p.connects h
  exact p.high hj hh

lemma tiny (hi : i ∈ defects q A) (hj : j ∈ defects q A)
    (hn : j ∉ link q A i) : meetMiss A j i ≤ 600*e := by
  have h : 2*meetMiss A i j < q :=
    lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hj,hi,hh⟩))
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [p.loss i hj,mul_le_mul_of_nonneg_right
    (show q ≤ 2*(q+1-meetMiss A i j) by omega) (nonneg A j i)]

lemma empty (i : X) : Disjoint (A i) (link q A i) := by
  apply disjoint_left.mpr
  intro j hj hl
  have hc : A i ∩ miss A j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    have ha := mem_inter.mpr ⟨p.swap hj,p.swap h₁⟩
    rw [(mem_miss.mp h₂).2] at ha
    exact notMem_empty _ ha
  have hh := (p.connects hl).2.2.1
  rw [meetMiss,hc,card_empty] at hh
  have := p.pos
  omega

end Few
end Full

end
end HMY
