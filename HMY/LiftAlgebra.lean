module

public import HMY.TwinEndpoint

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

def Sym (D : Wt X) : Prop := ∀ i j, D i j = D j i
def nn (D : Wt X) : Prop := ∀ i j, 0 ≤ D i j
def row (D : Wt X) (i : X) := ∑ j, D i j
def size (D : Wt X) (i : X) := ∑ j, |D i j|
def vol (D : Wt X) := ∑ i, size D i
def wt (D : Wt X) := ∑ i, row D i
def tp (D : Wt X) : Wt X := fun i j => D j i
def left (C : Board X X) (D : Wt X) : Wt X := fun i j => ∑ t ∈ C i, D t j
def rot (C : Board X X) (D : Wt X) : Wt X := fun i j => left C D i j - left C D j i
def mul (D E : Wt X) : Wt X := fun i j => ∑ t, D i t * E t j

def U (C : Board X X) : Wt X := fun i j => if j ∈ miss C i then 1 else 0
def W (C : Board X X) : Wt X := R C - U C

lemma R_sym (C : Board X X) : Sym (R C) := flip_R C
lemma U_sym (C : Board X X) : Sym (U C) := by
  intro i j
  simp only [U,miss_comm (i := i) (j := j)]

lemma U_nn (C : Board X X) : nn (U C) := by
  intro i j
  unfold U
  split <;> norm_num

lemma U_sq (C : Board X X) (i j : X) : (U C i j)^2 = U C i j := by
  unfold U
  split <;> norm_num

lemma R_U (C : Board X X) (i j : X) : R C i j * U C i j = 0 := by
  by_cases h : j ∈ miss C i
  · have hh := (mem_miss.mp h).2
    simp [R,hh]
  · simp [U,h]

lemma Sym.add (hd : Sym D) (he : Sym E) : Sym (D+E) := by
  intro i j
  simp only [Pi.add_apply,hd i j,he i j]

lemma Sym.sub (hd : Sym D) (he : Sym E) : Sym (D-E) := by
  intro i j
  simp only [Pi.sub_apply,hd i j,he i j]

lemma W_sym (C : Board X X) : Sym (W C) := (R_sym C).sub (U_sym C)

@[simp] lemma W_apply (C : Board X X) (i j : X) : W C i j = R C i j - U C i j := rfl
@[simp] lemma W_diag (C : Board X X) (i : X) : W C i i = 0 := by simp [U]

lemma W_abs (C : Board X X) (i j : X) : |W C i j| = R C i j + U C i j := by
  rw [W_apply,abs_eq_max_neg]
  have := R_nn C i j
  have := U_nn C i j
  rcases mul_eq_zero.mp (R_U C i j) with h|h <;> omega

lemma W_sq (C : Board X X) (i j : X) :
    (W C i j)^2 = (R C i j)^2 + U C i j := by
  rw [W_apply,sub_sq,U_sq,mul_assoc, R_U]
  ring

lemma Sym.mul_swap (hd : Sym D) (he : Sym E) (i j : X) :
    mul D E i j = mul E D j i := by
  apply sum_congr rfl
  intro t _
  rw [hd i t,he t j,mul_comm]

lemma nn.size_eq (hd : nn D) (i : X) : size D i = row D i :=
  sum_congr rfl fun j _ => abs_of_nonneg (hd i j)

lemma nn.row_le (hd : nn D) (i j : X) : D i j ≤ row D i :=
  single_le_sum (f := D i) (fun t _ => hd i t) (mem_univ _)

lemma nn.row_nn (hd : nn D) (i : X) : 0 ≤ row D i :=
  sum_nonneg fun t _ => hd i t

lemma size_lo (D : Wt X) (i : X) : 0 ≤ size D i :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma size_here (D : Wt X) (i j : X) : |D i j| ≤ size D i :=
  single_le_sum (f := fun t => |D i t|) (fun _ _ => abs_nonneg _) (mem_univ _)

lemma mul_size {d r : ℤ} (hd : size D i ≤ d) (he : ∀ j, size E j ≤ r) :
    size (mul D E) i ≤ d*r := by
  have hn : 0 ≤ r := (size_lo E i).trans (he i)
  unfold size mul
  apply le_trans (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _))
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd hn)
  rw [size,sum_mul]
  apply sum_le_sum
  intro j _
  simp_rw [abs_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)

lemma row_sub (D E : Wt X) (i : X) : row (D-E) i = row D i - row E i := by
  simp [row,sum_sub_distrib]

lemma row_add (D E : Wt X) (i : X) : row (D+E) i = row D i + row E i := by
  simp [row,sum_add_distrib]

lemma left_sym (hd : Sym D) (C : Board X X) (i j : X) :
    left C D i j = ∑ t ∈ C i, D j t := sum_congr rfl fun t _ => hd t j

lemma left_add (C : Board X X) (D E : Wt X) : left C (D+E) = left C D + left C E := by
  funext i j
  simp [left,sum_add_distrib]

lemma left_sub (C : Board X X) (D E : Wt X) : left C (D-E) = left C D - left C E := by
  funext i j
  simp [left,sum_sub_distrib]

lemma rot_add (C : Board X X) (D E : Wt X) : rot C (D+E) = rot C D + rot C E := by
  funext i j
  simp only [rot,left_add,Pi.add_apply]
  ring

lemma rot_sub (C : Board X X) (D E : Wt X) : rot C (D-E) = rot C D - rot C E := by
  funext i j
  simp only [rot,left_sub,Pi.sub_apply]
  ring

lemma skew (C : Board X X) (D : Wt X) (i j : X) : rot C D i j = -rot C D j i := by
  unfold rot; ring

lemma wt_flip (D : Wt X) : wt (tp D) = wt D := sum_comm

lemma vol_flip (D : Wt X) : vol (tp D) = vol D := sum_comm

lemma vol_add (D E : Wt X) : vol (D+E) ≤ vol D + vol E := by
  unfold vol size
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

lemma vol_sub (D E : Wt X) : vol (D-E) ≤ vol D + vol E := by
  unfold vol size
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub _ _

lemma vol_rotate (C : Board X X) (D : Wt X) :
    vol (rot C D) ≤ 2 * vol (left C D) := by
  change vol (left C D - tp (left C D)) ≤ _
  have h := vol_sub (left C D) (tp (left C D))
  rw [vol_flip] at h
  omega

end Lift

end
end HMY
