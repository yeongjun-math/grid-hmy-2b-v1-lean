module

public import HMY.LiftCombine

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

namespace Uniform
variable (p : Uniform q C)
include p

lemma col_rewrite (i j : X) :
    left C (W C) i j = ∑ t ∈ C j, W C i t := by
  have h := p.comm i j
  rw [rot] at h
  rw [sub_eq_zero.mp h,left_sym (W_sym C)]

lemma col_bound (i j : X) : |left C (W C) i j| ≤ errors C i := by
  rw [p.col_rewrite]
  simp_rw [W_apply]
  rw [sum_sub_distrib,abs_le]
  have hr := weight_total (R_nn C i) (C j)
  have hu := weight_total (U_nn C i) (C j)
  have ha := sum_nonneg (s:=C j) (fun t _ => R_nn C i t)
  have hb := sum_nonneg (s:=C j) (fun t _ => U_nn C i t)
  rw [← row,p.same] at hu
  rw [← errors] at hr
  omega

lemma col_mass (j : X) : ∑ i, |left C (W C) i j| ≤ 2 * ∑ t ∈ C j, errors C t := by
  simp_rw [p.col_rewrite]
  apply le_trans (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _))
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro t _
  simp_rw [W_sym C _ t]
  rw [← size,p.size_W]

lemma diagonal_energy (j : X) : 2 * errors C j ≤ ∑ i, (W C j i)^2 := by
  rw [← p.size_W]
  exact sum_le_sum fun t _ => int_linear_sq _

lemma col_energy (j : X) {r : ℤ} (hr : ∀ i, i ≠ j → errors C i ≤ r)
    (hn : 0 ≤ r) (hq : 2*r ≤ q) :
    (q-2*r)*(2 * errors C j) ≤ ∑ i, (left C (W C) i j)^2 := by
  let D : Wt X := fun i t => if i = j ∨ t = j then 0 else W C i t
  have hs : Sym D := by
    intro i t
    simp only [D,or_comm,W_sym C i t]
  have hb (i : X) : size D i ≤ 2*r := by
    by_cases h : i=j
    · simp [size,D,h]; omega
    apply le_trans _ (show size (W C) i ≤ 2*r by rw [p.size_W]; have := hr i h; omega)
    apply sum_le_sum
    intro t _
    unfold D
    split
    · rw [abs_zero]; exact abs_nonneg _
    exact le_rfl
  have he (i t : X) :
      D i t * (W C j i * W C j t) = W C i t * (W C j i * W C j t) := by
    unfold D
    split
    next h =>
      rcases h with rfl|rfl <;> rw [W_diag] <;> ring
    rfl
  have hh := schur hs hb (W C j)
  simp_rw [he] at hh
  rw [abs_le] at hh
  have hg := p.gram (W C j)
  rw [← row,p.sum_W] at hg
  have hload (i : X) : left C (W C) i j = load C (W C j) i := left_sym (W_sym C) _ _ _
  simp_rw [hload]
  linarith only [hg,hh.1,mul_le_mul_of_nonneg_left (p.diagonal_energy j) (sub_nonneg.mpr hq)]

lemma max_bound {b : ℤ} (he : 100*(b+1) ≤ q) (hn : 0 ≤ b)
    (hm : ∑ i, max (errors C i - 2) 0 ≤ b) : Tight q C := by
  refine ⟨p,fun x => ?_⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (errors C) ⟨x,mem_univ _⟩
  let r := errors C j
  have hr : 0 ≤ r := er_nn _ _
  have hb : r ≤ 2+b := by
    have := (single_le_sum (f:=fun t => max (errors C t-2) 0)
      (fun t _ => le_max_right _ _) (mem_univ j)).trans hm
    unfold r
    omega
  have h₁ := p.col_energy j (r:=r) (fun t _ => hj t (mem_univ _)) hr (by omega)
  have h₂ := p.col_mass j
  have h₃ (i : X) : (left C (W C) i j)^2 ≤
      2 * |left C (W C) i j| + r * max (errors C i - 2) 0 := by
    let a := |left C (W C) i j|
    have ha : 0 ≤ a := abs_nonneg _
    have hi : a ≤ errors C i := p.col_bound _ _
    have hx : a ≤ r := hi.trans (hj _ (mem_univ _))
    have hl : a-2 ≤ max (errors C i - 2) 0 := by omega
    have ht := mul_le_mul_of_nonneg_left hl ha
    rw [← sq_abs]
    change a^2 ≤ 2*a + _
    linarith only [ht,mul_le_mul_of_nonneg_right hx (le_max_right (errors C i-2) 0)]
  have h₄ := sum_le_sum (s:=univ) fun i _ => h₃ i
  simp only [sum_add_distrib,← mul_sum] at h₄
  have h₅ := weight_total (w:=fun t => max (errors C t-2) 0) (fun _ => le_max_right _ _) (C j)
  have h₆ := sum_le_sum (s:=C j) fun i _ =>
    (show errors C i ≤ 2 + max (errors C i-2) 0 by omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,p.deg] at h₆
  have ht : r ≤ 4 := by
    change (q-2*r)*(2*r) ≤ _ at h₁
    by_contra! h
    have hq : 5 ≤ r := by omega
    have hu := mul_le_mul_of_nonneg_right (show 100*r ≤ 2*q by omega) hr
    have hv := mul_le_mul_of_nonneg_right (show 100*b ≤ q by omega) hr
    have hl := mul_le_mul_of_nonneg_left hq p.pos.le
    linarith only [h₁,h₄,h₂,h₅,h₆,hm,hu,hv,hl,he,hn,p.large,mul_le_mul_of_nonneg_left hm hr]
  exact (hj x (mem_univ _)).trans ht


/-- A single row may initially be much worse. Its own diagonal term
is absent from the quadratic error in the column energy. -/
lemma one_bound (s : X) {e : ℤ} (he : 1 ≤ e) (hs : 1000*e ≤ q)
    (hr : errors C s ≤ q+e+2)
    (ht : ∀ i, i ≠ s → errors C i ≤ 3+e)
    (hb : ∑ i ∈ C s, errors C i ≤ 6*q) : errors C s ≤ 100*e := by
  have h₁ := p.col_energy s ht (by omega) (by omega)
  have h₂ := p.col_mass s
  have h₃ (i : X) : (left C (W C) i s)^2 ≤
      (3+e) * |left C (W C) i s| + (if i=s then (errors C s)^2 else 0) := by
    by_cases hi : i=s
    · subst i
      rw [ite_eq_left rfl]
      have ha := p.col_bound s s
      have := (sq_le_sq₀ (abs_nonneg _) (er_nn C s)).mpr ha
      rw [sq_abs] at this
      exact this.trans (le_add_of_nonneg_left (mul_nonneg (by omega) (abs_nonneg _)))
    rw [ite_eq_right hi,add_zero,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right ((p.col_bound i s).trans (ht i hi)) (abs_nonneg _)
  have h₄ := sum_le_sum (s := univ) fun i _ => h₃ i
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ _)] at h₄
  have ha := mul_le_mul_of_nonneg_left (show ∑ i, |left C (W C) i s| ≤ 12*q by omega)
    (show 0 ≤ 3+e by omega)
  have hu := mul_le_mul_of_nonneg_right (show q ≤ 2*(2*(q-2*(3+e))-errors C s) by omega)
    (er_nn C s)
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [h₁,h₄,ha,hu,mul_le_mul_of_nonneg_left he p.pos.le,p.pos]

end Uniform

end Lift

end
end HMY
