module

public import HMY.LiftAlgebra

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

structure Uniform (q : ℤ) (C : Board X X) : Prop where
  large : 1000 ≤ q
  order : (Fintype.card X : ℤ) = q^2+q+1
  deg : ∀ i, (#(C i):ℤ) = q+1
  sym : dual C = C

structure Tight (q : ℤ) (C : Board X X)  : Prop extends Uniform q C where
  maxR : ∀ i, errors C i ≤ 4


namespace Uniform
variable (p : Uniform q C)
include p

lemma adj : i ∈ C j ↔ j ∈ C i := symm_mem p.sym

lemma swap (h : i ∈ C j) : j ∈ C i := p.adj.mp h

lemma pos : 0 < q := by have := p.large; omega

lemma co (i j : X) : (#(C i ∩ C j):ℤ) = 1 + (if i = j then q else 0) + W C i j := by
  rw [meet_signed,p.deg,W_apply,U]
  split <;> ring

lemma sum_left (w : X → ℤ) :
    ∑ i, (∑ x ∈ C i, w x) = (q+1) * ∑ x, w x := by
  change ∑ i, load C w i = _
  rw [load_all,p.sym]
  simp_rw [p.deg,← sum_mul,mul_comm]

lemma sum_W (i : X) : row (W C) i = 0 := by
  have h := sum_meet C i univ
  rw [p.sym] at h
  simp only [inter_univ,p.co,p.deg,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),
    sum_const,card_univ,p.order,nsmul_eq_mul] at h
  unfold row
  linarith

lemma same (i : X) : row (U C) i = errors C i := by
  have h := p.sum_W i
  unfold W at h
  rw [row_sub] at h
  change _ = row (R C) _
  omega

lemma size_W (i : X) : size (W C) i = 2 * errors C i := by
  unfold size
  simp_rw [W_abs,sum_add_distrib]
  change errors C i + row (U C) i = _
  rw [p.same]; ring

lemma comm (i j : X) : rot C (W C) i j = 0 := by
  have h := sum_meet C i (C j)
  rw [p.sym] at h
  simp only [p.co,sum_add_distrib,sum_ite_eq, sum_ite_eq',sum_const,
    nsmul_eq_mul,p.deg] at h
  simp only [p.adj (i:=i) (j:=j)] at h
  unfold rot left
  simp_rw [W_sym C _ j]
  simp_rw [W_sym C _ i]
  simp_rw [W_sym C _ j] at h
  linarith

lemma rot_eq : rot C (R C) = rot C (U C) := by
  funext i j
  have h := p.comm i j
  rw [W,rot_sub,Pi.sub_apply,Pi.sub_apply] at h
  exact sub_eq_zero.mp h

lemma left_row (D : Wt X) (i : X) : row (left C D) i = ∑ x ∈ C i, row D x := by
  unfold row left
  rw [sum_comm]

lemma left_col (D : Wt X) (i : X) :
    ∑ j, left C D j i = (q+1) * ∑ j, D j i := p.sum_left (fun j => D j i)

lemma rot_row (hd : Sym D) (i : X) : row (rot C D) i =
    ∑ x ∈ C i, row D x - (q+1) * row D i := by
  change row (left C D - tp (left C D)) i = _
  rw [row_sub,p.left_row]
  unfold row tp
  rw [p.left_col]
  simp_rw [hd _ i]

lemma vol_left (D : Wt X) : vol (left C D) ≤ (q+1) * vol D := by
  unfold vol
  rw [← p.sum_left]
  apply sum_le_sum
  intro i _
  unfold size left
  apply le_trans (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _))
  rw [sum_comm]

lemma vol_rot (D : Wt X) : vol (rot C D) ≤ 2*(q+1) * vol D := by
  have := vol_rotate C D
  linarith only [this,p.vol_left D]

lemma square_left (D : Wt X) (i j : X) :
    left C (left C D) i j = (∑ t, D t j) + q * D i j + mul (W C) D i j := by
  change ∑ t ∈ C i, load C (fun x => D x j) t = _
  rw [load_sum,p.sym]
  simp_rw [p.co,mul_add,mul_one, mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    ite_eq_left (mem_univ _)]
  unfold mul
  rw [mul_comm]
  congr 1
  exact sum_congr rfl fun x _ => by rw [W_sym C x i,mul_comm]

lemma rot_twice (hd : Sym D) (i j : X) : rot C (rot C D) i j =
    row D j - row D i + mul (W C) D i j - mul D (W C) i j := by
  have h (i j : X) : left C (rot C D) i j = left C (left C D) i j -
      ∑ x ∈ C i, ∑ y ∈ C j, D y x := by
    simp [left,rot,sum_sub_distrib]
  have hs : ∑ x ∈ C i, ∑ y ∈ C j, D y x = ∑ y ∈ C j, ∑ x ∈ C i, D x y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hd y x
  have he (j : X) : (∑ t, D t j) = row D j := sum_congr rfl fun _ _ => hd _ _
  rw [rot,h,h,hs,p.square_left,p.square_left,he,he,(W_sym C).mul_swap hd j i,hd j i]
  ring

end Uniform

end Lift

end
end HMY
