module

public import HMY.CandStarSquare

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


def above (A : Board X X) : Wt X := fun i j => max (R A i j-1) 0
lemma above_nn (A : Board X X) : nn (above A) := fun _ _ => le_max_right _ _
lemma R_above (A : Board X X) (i j : X) : R A i j ≤ 1 + above A i j := by unfold above; omega
lemma above_sq (A : Board X X) (i j : X) : (above A i j)^2 ≤ tax A i j := by
  by_cases h : 1 ≤ R A i j
  · rw [above,max_eq_left (by omega : 0 ≤ R A i j-1),tax]; linarith only [h]
  rw [above,max_eq_right (by omega : R A i j-1 ≤ 0)]
  simpa using tax_nn A i j

namespace Candidate
variable (p : Candidate q A)
include p

lemma null_U (hi : i ∈ A x) : left A (U A) x i = 0 := by
  exact sum_eq_zero fun y hy =>
    ite_eq_right (not_missed (p.swap hy) (p.swap hi))

lemma local_symmetry (hi : i ∈ A x) :
    stripe (R A) (A x) i = load A (R A x) i := by
  have ht := p.comm x i
  rw [ite_eq_left hi,rot,rot,p.null_U hi,p.null_U (p.swap hi),
    left_sym (R_sym A),left_sym (R_sym A)] at ht
  change load A (R A i) x - load A (R A x) i - (0-0) = 0 at ht
  change load A (R A i) x = _
  omega

lemma extra_load (i : X) :
    ∑ j ∈ A i, load A (above A i) j ≤ 2*row (tax A) i := by
  have he (j : X) (_ : j ∈ univ) :
      above A i j * (#(A j ∩ A i):ℤ) ≤ 2*tax A i j := by
    by_cases ht : 1 < R A i j
    · rw [inter_comm,R_eq (show 0 < R A i j by omega),above,
        max_eq_left (by omega : 0 ≤ R A i j - 1),tax]
      linarith only [sq_nonneg (R A i j - 1)]
    rw [above,max_eq_right (by omega : R A i j - 1 ≤ 0),zero_mul]
    have := tax_nn A i j; omega
  rw [load_sum,p.sym,row,mul_sum]
  exact sum_le_sum he

lemma level_cap (hi : i ∈ A x) :
    max (linkDegree A (A x) i - q) 0 ≤
      1 + negW q A i + load A (above A x) i := by
  have he : linkDegree A (A x) i ≤ stripe (R A) (A x) i :=
    sum_le_sum fun j _ => (bit_bounds A i j).1
  rw [p.local_symmetry hi] at he
  have hv := sum_le_sum (s:=A i) fun j _ => R_above A x j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,deg_f q A i] at hv
  change load A (R A x) i ≤ q+1-f q A i+load A (above A x) i at hv
  have hm : 0 ≤ load A (above A x) i := sum_nonneg fun j _ => above_nn _ _ _
  unfold negW; omega

end Candidate

end Full

end
end HMY
