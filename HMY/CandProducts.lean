module

public import HMY.CandAreas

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


lemma block_nn (A : Board X X) (S : Finset X) (h : nn D) : nn (block A S D) :=
  fun _ _ => sum_nonneg fun _ _ => mul_nonneg (line_nn _ _ _) (h _ _)
lemma block_mono (A : Board X X) (S : Finset X) (i j : X)
    (h : ∀ l ∈ S, D l j ≤ E l j) : block A S D i j ≤ block A S E i j :=
  sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (h l hl) (line_nn A i l)

lemma block_set (A : Board X X) (S : Finset X) (D : Wt X) (i j : X) :
    block A S D i j = ∑ l ∈ A i ∩ S, D l j := by
  rw [block]; unfold line; rw [inc_sum,inter_comm]
lemma block_cut (A : Board X X) (S : Finset X) (D : Wt X) (i j : X) :
    block A (univ \ S) D i j + block A S D i j = left A D i j := by
  unfold block line
  rw [sum_sdiff (subset_univ _),inc_sum,univ_inter]; rfl

lemma block_sub (A : Board X X) (S : Finset X) (D E : Wt X) :
    block A S (D-E) = block A S D - block A S E := by
  funext i j; simp [block,mul_sub,sum_sub_distrib]

lemma block_line (g : Plain A) (S : Finset X) (i j : X) :
    block A S (line A) i j = meetOn A S i j := by
  rw [meetOn_sum]; exact sum_congr rfl fun v _ => by rw [line_sym g v j]

lemma block_col (g : Plain A) (S T : Finset X) (D : Wt X) (j : X) :
    col (block A S D) T j = ∑ l ∈ S, touch A T l * D l j := by
  unfold col block
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_mul,← col, col_eq (line_sym g),stripe_line]

lemma block_pair (g : Plain A) (S T J : Finset X) (D E : Wt X) (j k : X) :
    ∑ i ∈ T, block A S D i j * block A J E i k =
      ∑ a ∈ S, ∑ b ∈ J, meetOn A T a b * (D a j * E b k) := by
  simp only [block,sum_mul_sum]
  simp only [meetOn_sum,sum_mul]
  have hh (a : X) : ∑ b ∈ J, ∑ x ∈ T, line A a x * line A b x * (D a j * E b k) =
      ∑ x ∈ T, ∑ b ∈ J, line A a x * line A b x * (D a j * E b k) := sum_comm
  simp_rw [hh]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  rw [line_sym g a i,line_sym g b i]; ring

lemma block_energy (g : Plain A) (S T : Finset X) (D : Wt X) (j : X) :
    ∑ i ∈ T, (block A S D i j)^2 =
      ∑ a ∈ S, ∑ b ∈ S, meetOn A T a b * (D a j * D b j) := by
  simp only [sq]
  exact block_pair g _ _ _ _ _ _ _

lemma sliced_rank (D : Wt X) (S : Finset X) (u : X → ℤ) (hz : 0 ≤ h)
    (hd : area D S S ≤ h^2) :
    ∑ a ∈ S, ∑ b ∈ S, D a b * (u a * u b) ≤ h*∑ a ∈ S, (u a)^2 := by
  apply cs_root (mul_nonneg hz (sum_nonneg fun _ _ => sq_nonneg _))
  apply (matrix_cs S S D (fun a b => u a * u b)).trans
  simp only [mul_pow,← mul_sum,← sum_mul]
  rw [sq (∑ a ∈ S, (u a)^2)]
  exact mul_le_mul_of_nonneg_right hd (mul_self_nonneg _)

end Full

end
end HMY
