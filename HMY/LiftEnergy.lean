module

public import HMY.LiftRegular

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

def ind (S : Finset X) (x : X) : ℤ := if x ∈ S then 1 else 0

lemma ind_nn (S : Finset X) (x : X) : 0 ≤ ind S x := by unfold ind; split <;> norm_num
lemma ind_le (S : Finset X) (x : X) : ind S x ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_sq (S : Finset X) (x : X) : ind S x ^ 2 = ind S x := by
  unfold ind; split <;> norm_num
lemma sum_ind (S : Finset X) : ∑ x, ind S x = (#S:ℤ) := by simp [ind]
lemma load_ind (C : Board X X) (S : Finset X) (i : X) :
    load C (ind S) i = (#(C i ∩ S):ℤ) := by
  rw [inter_comm,card_inter_sum]; rfl

lemma inc_sum (S T : Finset X) (f : X → ℤ) :
    ∑ x ∈ S, ind T x * f x = ∑ x ∈ S ∩ T, f x := by simp [ind,ite_mul,sum_ite_mem]

lemma cs_on (S : Finset X) (f : X → ℤ) :
    (∑ x ∈ S, f x)^2 ≤ (#S:ℤ) * ∑ x, (f x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (weight_total (fun t => sq_nonneg (f t)) S)
    (Int.natCast_nonneg _))

lemma schur (hd : Sym D) {r : ℤ} (hr : ∀ i, size D i ≤ r) (w : X → ℤ) :
    |∑ i, ∑ j, D i j * (w i*w j)| ≤ r * ∑ i, (w i)^2 := by
  let A := ∑ i, ∑ j, |D i j| * (w i)^2
  have ha : A ≤ r * ∑ i, (w i)^2 := by
    unfold A
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hb : (∑ i, ∑ j, |D i j| * (w j)^2) = A := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hd i j]
  have h (i j : X) : 2*|D i j * (w i*w j)| ≤
      |D i j| * (w i)^2 + |D i j| * (w j)^2 := by
    rw [abs_mul,abs_mul]
    have ht : 2*(|w i| * |w j|) ≤ (w i)^2+(w j)^2 := by
      nlinarith [sq_nonneg (|w i| - |w j|),sq_abs (w i),sq_abs (w j)]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg (D i j))]
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp_rw [← mul_sum,sum_add_distrib] at he
  rw [hb] at he
  have ht := (abs_sum_le_sum_abs (fun i => ∑ j, D i j * (w i*w j)) univ).trans
    (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _))
  unfold A at *
  omega

lemma Uniform.gram (p : Uniform q C) (w : X → ℤ) :
    ∑ i, (load C w i)^2 =
      (∑ i, w i)^2 + q * ∑ i, (w i)^2 + ∑ i, ∑ j, W C i j * (w i*w j) := by
  have he (i : X) : w i * load C (load C w) i = w i * (∑ j, w j) + q * (w i)^2 +
      ∑ j, W C i j * (w i*w j) := by
    have hh := p.square_left (fun j _ => w j) i i
    change load C (load C w) i = (∑ j, w j) + q*w i + ∑ j, W C i j*w j at hh
    rw [hh,mul_add,mul_add,mul_sum]
    congr 1
    · ring
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hh := load_swap C w (load C w)
  rw [p.sym] at hh
  simp_rw [he,sum_add_distrib,← sum_mul,← mul_sum] at hh
  simp only [sq (load C w _),sq (∑ i, w i)]
  exact hh

namespace Tight
variable (p : Tight q C)
include p

lemma code (h : i ≠ j) : (#(C i ∩ C j):ℤ) ≤ 5 := by
  have hl := R_le (G := C) h
  have ht : R C i j ≤ errors C i := nn.row_le (D := R C) (R_nn C) i j
  have := p.maxR i
  omega

lemma W_bound (i : X) : size (W C) i ≤ 8 := by rw [p.size_W]; have := p.maxR i; omega

lemma inc_energy (S : Finset X) :
    ∑ i, (#(C i ∩ S):ℤ)^2 ≤ (#S:ℤ)^2 + (q+8)*(#S:ℤ) := by
  have hh := p.gram (ind S)
  have ht := (le_abs_self _).trans (schur (W_sym C) p.W_bound (ind S))
  simp_rw [ind_sq,sum_ind] at ht
  simp_rw [load_ind,ind_sq,sum_ind] at hh
  linarith only [hh,ht]

lemma between (S T : Finset X) :
    (∑ i ∈ S, (#(C i ∩ T):ℤ))^2 ≤ (#T:ℤ)*((#S:ℤ)^2 + (q+8)*(#S:ℤ)) := by
  rw [inter_swap C p.sym S T]
  exact (cs_on T (fun i => (#(C i ∩ S):ℤ))).trans (mul_le_mul_of_nonneg_left
    (p.inc_energy S) (Int.natCast_nonneg _))
end Tight

end Lift

end
end HMY
