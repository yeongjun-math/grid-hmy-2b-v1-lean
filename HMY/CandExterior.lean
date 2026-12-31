module

public import HMY.CandDebtLower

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


def spill (q : ℤ) (A : Board X X) : Wt X :=
  fun i j => R A i j + if i=j then gap q A i else 0
def peripheral (q : ℤ) (A : Board X X) (x : X) : Wt X :=
  fun i j => tile (spill q A) ((A i).erase x) ((A j).erase x)
lemma spill_nn (q : ℤ) (A : Board X X) : nn (spill q A) := by
  intro i j
  apply add_nonneg (R_nn _ _ _)
  split
  · exact gap_nn _ _ _
  exact le_rfl
lemma peripheral_nn (q : ℤ) (A : Board X X) (x : X) : nn (peripheral q A x) :=
  fun _ _ => tile_nn (spill_nn _ _) _ _
lemma spill_bound (q : ℤ) (A : Board X X) (i j : X) :
    -spill q A i j ≤ debtMap q A i j := by
  unfold spill gap debtMap
  have := neg_le_abs (f q A i)
  have := U_nn A i j
  split <;> omega

namespace Candidate
variable (p : Candidate q A)
include p

lemma erase_count (x : X) (v : X → ℤ) :
    ∑ i ∈ A x, (∑ j ∈ (A i).erase x, v j) =
      ∑ j, v j * meetOff A univ x j := by
  let w := fun j => if x=j then 0 else v j
  have he (i : X) (hi : i ∈ A x) : (∑ j ∈ (A i).erase x, v j) = load A w i := by
    unfold load
    rw [← add_sum_erase _ _ (p.swap hi),show w x = 0 by simp [w],zero_add]
    exact sum_congr rfl fun j hj => (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm
  rw [sum_congr rfl he,load_sum,p.sym]
  apply sum_congr rfl; intro j _
  by_cases h : x=j
  · subst j; simp [w,meetOff]
  simp [w,h,meetOff,meetOn,inter_comm (A x) (A j)]

lemma erase_tile (x : X) (D : Wt X) :
    tile (fun i j => tile D ((A i).erase x) ((A j).erase x)) (A x) (A x) =
      ∑ i, ∑ j, D i j * (meetOff A univ x i * meetOff A univ x j) := by
  have he (i : X) :
      (∑ l ∈ A x, tile D ((A i).erase x) ((A l).erase x)) =
      ∑ a ∈ (A i).erase x, ∑ b, D a b * meetOff A univ x b := by
    unfold tile stripe
    rw [sum_comm]
    exact sum_congr rfl fun a _ => p.erase_count x (D a)
  unfold tile stripe
  change (∑ i ∈ A x, ∑ l ∈ A x, tile D ((A i).erase x) ((A l).erase x)) = _
  rw [sum_congr rfl (fun i _ => he i),p.erase_count]
  apply sum_congr rfl; intro i _
  rw [sum_mul]
  apply sum_congr rfl; intro j _; ring

lemma spill_wt : wt (spill q A) ≤ 3*q^2 := by
  have hh : wt (spill q A) = (∑ i, errors A i) + gaps q A := by
    simp [wt,row,spill,errors,gaps,sum_add_distrib]
  linarith only [hh,p.total_R,p.gap_total,p.pos,mul_le_mul_of_nonneg_right
    (show 1000 ≤ q by have := p.large; omega) p.pos.le]

lemma spill_sq : ∑ i, ∑ j, (spill q A i j)^2 ≤ (3*q)^2 := by
  have he (i j : X) : (spill q A i j)^2 =
      (R A i j)^2 + (if i=j then (f q A i)^2 else 0) := by
    by_cases h : i=j
    · subst j; simp [spill,gap]
    simp [spill,h]
  simp only [he,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
  linarith only [p.f_square,R_sq p.plain,p.cycles_max,p.pos,sq_nonneg q,mul_le_mul_of_nonneg_right p.large p.pos.le]

end Candidate

end Full

end
end HMY
