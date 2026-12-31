module

public import HMY.CandTraces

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

lemma switch_four (S T J L : Finset X) (F : X → X → X → X → ℤ) :
    ∑ i ∈ S, ∑ j ∈ T, ∑ x ∈ J, ∑ y ∈ L, F i j x y =
      ∑ x ∈ J, ∑ y ∈ L, ∑ i ∈ S, ∑ j ∈ T, F i j x y := by
  have hx (i : X) (j : X) := sum_product' J L (F i j)
  have hy (x y : X) := sum_product' S T (fun i j => F i j x y)
  simp_rw [← hx,← hy]
  rw [← sum_product' S T,← sum_product' J L]
  rw [sum_comm]

lemma meetOn_switch (g : Plain A) (S T J L : Finset X) :
    ∑ i ∈ S, ∑ j ∈ T, meetOn A J i j * meetOn A L i j =
      ∑ x ∈ J, ∑ y ∈ L, meetOn A S x y * meetOn A T x y := by
  simp only [meetOn_sum,sum_mul_sum]
  rw [switch_four]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [line_sym g i x,line_sym g i y,line_sym g j x,line_sym g j y]; ring

lemma meetOn_identity (g : Plain A) (S J L : Finset X) :
    tile (meetOn A S) J L = ∑ i ∈ S, touch A J i * touch A L i := by
  unfold tile stripe
  simp only [meetOn_sum,← stripe_line,stripe,sum_mul_sum]
  have h (x : X) : ∑ y ∈ L, ∑ i ∈ S, line A x i * line A y i =
      ∑ i ∈ S, ∑ y ∈ L, line A x i * line A y i := sum_comm
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [line_sym g i x,line_sym g i y]

lemma off_switch (g : Plain A) (S J L : Finset X) :
    tile (through A J L) S S = ∑ i ∈ J, ∑ j ∈ L, pairs (meetOn A S i j) := by
  have h (i j : X) : through A J L i j =
      meetOn A J i j * meetOn A L i j - (if i=j then touch A J i * touch A L i else 0) := by
    by_cases e : i=j
    · subst j; simp [through,meetOff,meetOn,touch]
    simp [through,meetOff,e]
  have he (i : X) (hi : i ∈ S) : (∑ j ∈ S, if i=j then touch A J i * touch A L i else 0) =
      touch A J i * touch A L i := by rw [sum_ite_eq,ite_eq_left hi]
  unfold tile stripe
  simp_rw [h,sum_sub_distrib]
  rw [sum_congr rfl he,meetOn_switch g,← meetOn_identity g]
  simp [pairs,mul_sub,tile,stripe,sum_sub_distrib]


lemma meetOff_total (g : Plain A) (S J : Finset X) :
    tile (meetOff A J) S S = ∑ i ∈ J, pairs (touch A S i) := by
  rw [restrict_pairs g]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases e : i=j
  · subst j; simp [meetOff]
  simp [meetOff,meetOn,e]

lemma turns_switch (g : Plain A) (S J : Finset X) :
    tile (turns A J) S S = tile (turns A S) J J := by
  have h : turns A J = through A J J - meetOff A J := by
    funext i j
    simp [turns,through,pairs,mul_sub]
  have hm (i j : X) : turns A S i j = pairs (meetOn A S i j) -
      (if i = j then pairs (touch A S i) else 0) := by
    by_cases e : i=j
    · subst j; simp [turns,meetOff,meetOn,touch,pairs]
    simp [turns,meetOff,e]
  rw [h,tile_sub,off_switch g,meetOff_total g]
  have he (i : X) (hi : i ∈ J) : (∑ j ∈ J, if i=j then pairs (touch A S i) else 0) =
      pairs (touch A S i) := by rw [sum_ite_eq,ite_eq_left hi]
  unfold tile stripe
  simp_rw [hm,sum_sub_distrib]
  rw [sum_congr rfl he]

lemma through_switch (g : Plain A) (S : Finset X) (h : Disjoint J L) :
    tile (through A J L) S S = tile (turns A S) J L := by
  rw [off_switch g]
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  have he : i ≠ j := by intro he; subst j; exact disjoint_left.mp h hi hj
  rw [turns,meetOff,ite_eq_right he]

lemma turn_cost (A : Board X X) (S T : Finset X) :
    tile (turns A univ) S T = tile (tax A) S T + 2*tile (R A) S T := by
  simp only [tile,stripe,turns_full,sum_add_distrib,← mul_sum]
lemma turn_total (g : Plain A) :
    wt (turns A univ) = (#(squares A):ℤ) := by
  rw [R_total g]
  simp only [wt,row,turns_full,tax,errors,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

end Full

end
end HMY
