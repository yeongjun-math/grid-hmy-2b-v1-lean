module

public import HMY.FewRound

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

def patched (q : ℤ) (A : Board X X) : Board X X := fun i => A i ∪ link q A i

namespace Few
variable (p : Few q e A)
include p


lemma subset (i : X) : link q A i ⊆ defects q A := fun _ h => (p.connects h).2.1
lemma card_le (i : X) : (#(link q A i):ℤ) ≤ 3 :=
  (Int.ofNat_le.mpr (card_le_card (p.subset i))).trans p.few

lemma cover (hi : i ∈ defects q A) : q*(#(miss A i):ℤ) ≤
    q*((#(link q A i):ℤ)*(q+1)) + 5000*e*q := by
  have he := p.base
  have hq := p.pos
  have hh (j : X) (hj : j ∈ defects q A) :
      meetMiss A i j * meetMiss A j i ≤
       (if j ∈ link q A i then (q+1)^2 else 0) + 600*e*(q+1) := by
    split
    next =>
      have h := mul_le_mul (p.meet_le i j) (p.meet_le j i)
        (nonneg _ _ _) (show 0 ≤ q+1 by omega)
      nlinarith only [h,mul_nonneg (show 0 ≤ 600*e by omega) (show 0 ≤ q+1 by omega)]
    next hn =>
      have h := mul_le_mul (p.meet_le i j) (p.tiny hi hj hn)
        (nonneg _ _ _) (show 0 ≤ q+1 by omega)
      linarith only [h]
  have h₁ := sum_le_sum hh
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (p.subset i),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (p.card_le i) (show 0 ≤ q+1 by omega)
  have h₃ := mul_le_mul_of_nonneg_right p.few (show 0 ≤ 600*e*(q+1) by positivity)
  linarith only [h₁,h₂,h₃,p.lower i,mul_le_mul_of_nonneg_right he hq.le,
    mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ e by omega),he,hq]

lemma mass_link (i : X) :
    (#(link q A i):ℤ)*(q+1-600*e) ≤ (#(miss A i):ℤ)+36*e := by
  have h := isum_lo (s:=link q A i) (w:=fun j => meetMiss A j i) fun j hj =>
    p.high (p.connects hj).1 (p.connects hj).2.2.1
  exact h.trans ((weight_mono (fun _ => nonneg _ _ _) (p.subset i)).trans (p.stripe i))

lemma exact (i : X) : (#(link q A i):ℤ) = f q A i := by
  by_cases hi : i ∈ defects q A
  · have hc := p.card_le i
    have he := p.base
    have hq := p.small_q
    have h₁ := (mul_le_mul_iff_right₀ p.pos).mp (show
        q*(#(miss A i):ℤ) ≤ q*((#(link q A i):ℤ)*(q+1)+5000*e) from by
        linarith only [p.cover hi])
    have h₂ := p.mass_link i
    have h₃ := p.miss_size i
    have h₄ := mul_le_mul_of_nonneg_right hc (show 0 ≤ e by omega)
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have := mul_le_mul_of_nonneg_left (show (#(link q A i):ℤ)+1 ≤ f q A i by omega) p.pos.le
      linarith only [h₁,h₃.1,hc,he,hq,this]
    · have := mul_le_mul_of_nonneg_left (show f q A i+1 ≤ (#(link q A i):ℤ) by omega) p.pos.le
      linarith only [h₂,h₃.2,h₄,hq,he,this,Int.natCast_nonneg (#(link q A i))]
  · have h : link q A i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => hi (p.connects h).1
    rw [h,card_empty,p.defect_off hi,Int.natCast_zero]

lemma reg : Lift.Uniform q (patched q A) := by
  refine ⟨by have := p.large; omega,p.order,?_,?_⟩
  · intro i
    rw [patched,card_union_of_disjoint (p.empty i),Nat.cast_add,p.exact,deg_f q]; ring
  · ext i j
    have h : j ∈ link q A i ↔ i ∈ link q A j := sym_mem p.symmetric
    simp only [mem_dual,patched,mem_union,h,p.adj (i:=i) (j:=j)]

lemma thin_loops : #(loops (patched q A)) ≤ 3 := by
  have h : loops (patched q A) ⊆ defects q A := by
    intro i hi
    exact (p.connects ((mem_union.mp (mem_loops.mp hi)).resolve_left (p.plain.diag i))).1
  exact (card_le_card h).trans (by have := p.few;omega)

lemma old (hi : i ∉ defects q A) : patched q A i = A i := by
  have h : link q A i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => hi (p.connects h).1
  simp [patched,h]

end Few
end Full

end
end HMY
