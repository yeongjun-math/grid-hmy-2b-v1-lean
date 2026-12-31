module

public import HMY.CandCancel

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


namespace Settled
variable (p : Settled q r d A S)
include p

lemma transfer_entry (hi : i ∈ univ \ S) (j : X) :
    block A (univ \ S) (R A) i j =
      block A (univ \ S) (U A) i j + block A S (U A) i j +
      line A i j * f q A j - f q A j -
      block A S (R A) i j + tp (block A S (R A)) i j -
      tp (block A (univ \ S) (U A)) i j - tp (block A S (U A)) i j := by
  have hh := p.comm i j
  rw [rot,rot,← block_cut A S (R A) i j,← block_cut A S (R A) j i,
    ← block_cut A S (U A) i j,← block_cut A S (U A) j i,p.complete hi] at hh
  have hn : block A (univ \ S) (R A) j i = 0 := by
    rw [block]
    exact sum_eq_zero fun _ ha => by rw [p.clean _ ha _ hi,mul_zero]
  unfold tp
  by_cases h : j ∈ A i
  · rw [ite_eq_left h] at hh
    rw [line_on h]; linarith only [hh,hn]
  rw [ite_eq_right h] at hh
  rw [line_off h]; linarith only [hh,hn]

lemma identity (D : Wt X) :
    innerOn D (block A (univ \ S) (R A)) (univ \ S) S =
      innerOn D (block A (univ \ S) (U A)) (univ \ S) S +
      innerOn D (block A S (U A)) (univ \ S) S +
      innerOn D (fun i j => line A i j * f q A j) (univ \ S) S -
      innerOn D (fun _ j => f q A j) (univ \ S) S -
      innerOn D (block A S (R A)) (univ \ S) S +
      innerOn D (tp (block A S (R A))) (univ \ S) S -
      innerOn D (tp (block A (univ \ S) (U A))) (univ \ S) S -
      innerOn D (tp (block A S (U A))) (univ \ S) S := by
  have hh := sum_congr (s₁:=univ \ S) rfl fun i hi =>
    sum_congr (s₁:=S) rfl fun j _ => congrArg (D i j * ·) (p.transfer_entry hi j)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at hh
  exact hh

lemma center_up (h : Jump q r d e) (h' : Jump q r e a₀) :
    innerOn (centered q A S) (block A (univ \ S) (R A)) (univ \ S) S ≤ a₀*q^3 := by
  rw [p.identity]
  have hu := p.small_pair h h' (p.US h)
  have hv := p.small_pair h h' (p.UD h)
  have ht := p.small_pair h h' (p.TD h)
  have hr := p.small_pair h h' (p.PR h)
  have hf := p.small_pair h h' (p.Pf h)
  have upper {y : ℤ} (hy : 100*|y| ≤ a₀*q^3) : 100*y ≤ a₀*q^3 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans hy
  have lower {y : ℤ} (hy : 100*|y| ≤ a₀*q^3) : 100*(-y) ≤ a₀*q^3 :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)).trans hy
  linarith only [upper hf,lower hr,upper ht,lower hu,lower hv,p.internal_U h,p.line_U,p.constant_f h,
    h'.more₃ (i:=0) (by decide),mul_le_mul_of_nonneg_right h.strict (pow_pos p.pos 3).le,
    mul_pos h'.ep (pow_pos p.pos 3)]

end Settled

end Full

end
end HMY
