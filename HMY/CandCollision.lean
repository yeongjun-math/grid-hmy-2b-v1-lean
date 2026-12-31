module

public import HMY.CandSide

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
set_option exponentiation.threshold 10000

def clash (A : Board X X) (D : Wt X) (x j l : X) :=
  if j = l then (0:ℤ) else ∑ y ∈ A j ∩ A l, D x y

lemma clash_nn (hd : Side A D) (x j l : X) : 0 ≤ clash A D x j l := by
  unfold clash
  split
  · exact le_rfl
  exact sum_nonneg fun _ _ => hd.nnD _ _

lemma Side.left_union (hd : Side A D) (h : j ≠ l) (x : X) :
    left A D j x + left A D l x ≤ row D x + clash A D x j l := by
  rw [left_sym hd.symD,left_sym hd.symD,clash,ite_eq_right h,← sum_union_inter]
  exact add_le_add_left (weight_total (hd.nnD x) _) _

lemma sum_cut (T S : Finset X) (v : X → ℤ) :
    (∑ x ∈ T \ S, v x) + (∑ x ∈ T ∩ S, v x) = ∑ x ∈ T, v x := by
  have he : T \ (T ∩ S) = T \ S := by ext; simp
  have h := sum_sdiff (f:=v) (s₁ := T ∩ S) (s₂ := T) inter_subset_left
  rwa [he] at h

lemma Side.clash_sum (hd : Side A D) {k : ℤ} (hk : 0 ≤ k)
    (hs : ∀ y ∉ S, pressure A y ≤ k) (i j l : X) :
    ∑ x ∈ A i, clash A D x j l ≤ shadow A S i j + k*(pressure A j+1) := by
  by_cases ht : j=l
  · simp only [clash,ite_eq_left ht,sum_const_zero]
    exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => tag_nn A _)
      (mul_nonneg hk (by have := pressure_nn A j; omega))
  simp only [clash,ite_eq_right ht]
  have h₀ (x : X) (_ : x ∈ A i) : (∑ y ∈ A j ∩ A l, D x y) ≤
      (∑ y ∈ A j ∩ S, tag A (x,y)) + ∑ y ∈ (A j ∩ A l) \ S, D x y := by
    rw [add_comm (∑ y ∈ A j ∩ S, tag A (x,y)),← sum_cut (A j ∩ A l) S (D x)]
    exact add_le_add_right ((weight_mono (hd.nnD x)
      (inter_subset_inter inter_subset_left (Subset.refl _))).trans
        (sum_le_sum (fun y _ => hd.tag_le x y))) _
  apply le_trans (sum_le_sum h₀)
  rw [sum_add_distrib,← shadow,sum_comm (s:=A i) (t:=(A j ∩ A l) \ S)]
  apply add_le_add_right
  have hc : (#((A j ∩ A l) \ S):ℤ) ≤ pressure A j+1 := by
    have h := R_le (G:=A) ht
    have := press_here A j l
    have := card_le_card (sdiff_subset (s:=A j ∩ A l) (t:=S))
    omega
  rw [mul_comm]
  refine (isum_hi ?_).trans (mul_le_mul_of_nonneg_right hc hk)
  intro y hy
  simp_rw [hd.symD _ y]
  exact (weight_total (hd.nnD y) _).trans ((hd.row_bound y).trans (hs y (mem_sdiff.mp hy).2))

namespace Candidate
variable (p : Candidate q A)
include p

lemma double_step (hd : Side A D) (hj : f q A j = 0) (hl : f q A l = 0)
    (he : 0 < D i j) (hf : 0 < D i l) (hn : j = l → 2 ≤ D i j)
    (hi : x ∈ A i) :
    ind (scarce D) x ≤ ind (defects q A) x + left A (other A D) x j +
      left A (other A D) x l + clash A D x j l := by
  have h₁ := left_nn hd.alt.nnD A x j
  have h₂ := left_nn hd.alt.nnD A x l
  have h₃ := clash_nn hd x j l
  have h₄ := ind_nn (defects q A) x
  have h₅ := ind_le (scarce D) x
  by_cases hx : f q A x = 0
  · by_cases hs : row D x ≤ 1
    · have ha := p.transmit hd hx hj hi
      have hb := p.transmit hd hx hl hi
      by_cases ht : j=l
      · have hh : left A D j x ≤ row D x := by
          rw [left_sym hd.symD]
          exact weight_total (hd.nnD x) _
        have := hn ht
        omega
      have hh := hd.left_union ht x
      omega
    have : ind (scarce D) x = 0 := by simp [ind,scarce,hs]
    omega
  have : ind (defects q A) x = 1 := by simp [ind,defects,hx]
  omega

lemma double_sum (hd : Side A D) (hj : f q A j = 0) (hl : f q A l = 0)
    (he : 0 < D i j) (hf : 0 < D i l) (hn : j = l → 2 ≤ D i j)
    {k : ℤ} (hk : 0 ≤ k) (hs : ∀ y ∉ S, pressure A y ≤ k) :
    touch A (scarce D) i ≤ touch A (defects q A) i +
      2*pressure A i + 2*pressure A j + 2*pressure A l + shadow A S i j +
      k*(pressure A j+1) := by
  have hh := sum_le_sum (s:=A i) (fun x hx => p.double_step hd hj hl he hf hn hx)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← load,← load,load_ind,load_ind] at hh
  unfold touch
  linarith only [hh,p.cancel_count hd he,p.cancel_count hd hf,hd.clash_sum hk hs i j l]

end Candidate

end Full

end
end HMY
