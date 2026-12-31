module

public import HMY.LiftLast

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

def short (A : Board X X) := ∑ i, slots A i
def repeatedCost (A : Board X X) := ∑ i, ∑ j, ((R A i j)^2-R A i j)
def gap (q : ℤ) (A : Board X X) (i : X) := |f q A i|
def gaps (q : ℤ) (A : Board X X) := ∑ i, gap q A i

structure Candidate (q : ℤ) (A : Board X X) : Prop where
  plain : Plain A
  large : 10^210 ≤ q
  even : 2 ∣ q
  order : (Fintype.card X:ℤ) = q^2+q+1
  low : 1 ≤ deficit q A
  highF : deficit q A ≤ q+1
  cycles : (#(squares A):ℤ) ≤ 4*(q+1-deficit q A)*(q-1) + 8*(q-1)
  /-- The first clause allows a small linear surplus over the half benchmark.
  The second uses the shortfall to exclude the nearly two-partner case. -/
  reserve_gap : 10^55*((#(squares A):ℤ) - 4*q*(q-1)) ≤ q ∨
    q < 10^60*(short A-4*q)

namespace Candidate
variable (p : Candidate q A)
include p

lemma pos : 0 < q := by have := p.large; omega
lemma sz : (Fintype.card X:ℤ) = q^2+q+1+0 := by rw [p.order,add_zero]
lemma n_le : (Fintype.card X:ℤ) ≤ 2*q^2 := by rw [p.order]; nlinarith [p.large]
lemma sym : dual A = A := p.plain.sym
lemma adj : i ∈ A j ↔ j ∈ A i := sym_mem p.sym
lemma swap (h : i ∈ A j) : j ∈ A i := p.plain.flip h

lemma cycles_max : (#(squares A):ℤ) ≤ 4*q^2+4*q-8 := by
  linarith only [p.cycles,mul_le_mul_of_nonneg_right p.low
    (show 0 ≤ q-1 by have := p.pos; omega)]

lemma repeat_budget :
    (#(repeated A):ℤ) + (∑ i, errors A i) ≤ 2*(q+1-deficit q A)*(q-1) + 4*(q-1) := by
  linarith only [repeats_total p.plain,p.cycles]

lemma total_R : ∑ i, errors A i ≤ 2*q^2+2*q-4 := by
  linarith only [repeats_total p.plain,p.cycles_max,Int.natCast_nonneg (#(repeated A))]

lemma total_D : 3*q ≤ short A ∧ q * deficit q A ≤ short A ∧
    ∑ i, max (errors A i-2) 0 ≤ short A := by
  have h := total_slots A
  rw [Lift.total_def,p.order] at h
  have ht : 0 ≤ ∑ i, max (errors A i-2) 0 := sum_nonneg fun _ _ => le_max_right _ _
  unfold short
  have h₁ := p.total_R
  have h₂ := p.repeat_budget
  have hq := p.large
  have h₀ : 3*q ≤ short A := by
    rcases p.reserve_gap with hc|hf
    · have ht' := repeats_total p.plain
      unfold short
      linarith only [h,hc,ht,ht',Int.natCast_nonneg (#(repeated A)),p.pos]
    · have := p.pos; omega
  refine ⟨h₀,?_,?_⟩
  · by_cases hh : 2 ≤ deficit q A
    · linarith only [h,h₂,ht,hq,Int.natCast_nonneg (#(repeated A)),
        mul_le_mul_of_nonneg_left hh (show 0 ≤ q-2 by omega)]
    · rw [show deficit q A = 1 by have := p.low; omega]
      rw [← short]; have := p.pos; omega
  · linarith only [h,h₁]

lemma exact_budget :
    (∑ i, (#(miss A i):ℤ)) + (∑ i, (f q A i)^2) =
      (2*q+1)*deficit q A + (∑ i, errors A i) := by
  have h := signed_energy p.plain p.sz
  rw [R_total p.plain,zero_mul] at h
  linarith

lemma simple_budget :
    (∑ i, (#(miss A i):ℤ)) + (∑ i, (f q A i)^2) ≤ 2*q^2+8*q := by
  have h := p.exact_budget
  have t := p.repeat_budget
  have := p.highF
  have := p.large
  linarith only [h,t,p.highF,p.large,Int.natCast_nonneg (#(repeated A))]

lemma gram_bound : ∑ i, ∑ j, (errorGram q A i j)^2 ≤ (3*q)^2 := by
  rw [error_total p.plain p.sz]
  have hq := p.pos
  nlinarith only [p.cycles_max,mul_le_mul_of_nonneg_left p.highF
    (show 0 ≤ 2*q+1 by omega),p.large]

lemma norm (v : X → ℤ) :
    ∑ i, (load A v i)^2 ≤ (∑ i, v i)^2 + 4*q*∑ i, v i^2 := by
  have ht := norm_signed p.plain q (by have := p.pos; omega : 0 ≤ 3*q) p.gram_bound v
  rwa [show q+3*q = 4*q by ring] at ht

lemma between (S T : Finset X) :
    (∑ i ∈ S, (#(A i ∩ T):ℤ))^2 ≤ (#S:ℤ) * ((#T:ℤ)^2 + 4*q*(#T:ℤ)) := by
  have h := p.norm (ind T)
  simp_rw [ind_sq,sum_ind,load_ind] at h
  exact (cs_on _ _).trans (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _))

lemma signed (i : X) : (#(miss A i):ℤ) = q*f q A i + c q A i + errors A i := by
  simpa using signed_degree p.plain p.sz i


lemma holes :
    2*((∑ i, (#(miss A i):ℤ)) + (∑ i, (f q A i)^2)) + repeatedCost A =
      2*((2*q+1)*deficit q A) + (#(squares A):ℤ) := by
  have hh := p.exact_budget
  rw [R_total p.plain]
  simp only [repeatedCost,sum_sub_distrib]
  unfold errors at *
  linarith only [hh]

lemma holes_upper :
    2*((∑ i, (#(miss A i):ℤ)) + (∑ i, (f q A i)^2)) + repeatedCost A ≤
      4*q^2 + 16*q := by
  rw [p.holes]
  linarith only [p.cycles,p.highF,p.large]

lemma f_square : ∑ i, (f q A i)^2 ≤ 3*q^2 := by
  have h : 0 ≤ ∑ i, (#(miss A i):ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  nlinarith only [h,p.simple_budget,p.large]

end Candidate

end Full

end
end HMY
