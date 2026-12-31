module

public import HMY.CandSmallProducts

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


def form (D : Wt X) (S : Finset X) (v : X → ℤ) := ∑ a ∈ S, ∑ b ∈ S, D a b * (v a * v b)

lemma form_nn (hd : nn D) (S : Finset X) {v : X → ℤ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ form D S v := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
  mul_nonneg (hd _ _) (mul_nonneg (hv _) (hv _))

namespace Settled
variable (p : Settled q r d A S)
include p

lemma gram_outside (hi : i ∈ univ \ S) (hj : j ∈ univ \ S) :
    meetOn A univ i j = 1 + (if i=j then q else 0) - U A i j := by
  rw [meetOn,inter_univ,line_code,p.full_deg hi,p.clean i hi j hj]
  simp

lemma col_all (D : Wt X) (j : X) :
    col (block A (univ \ S) D) univ j = (q+1)*col D (univ \ S) j := by
  rw [block_col p.plain,col,mul_sum]
  apply sum_congr rfl
  intro a ha; rw [touch,inter_univ,p.full_deg ha]

lemma gram (D : Wt X) (j : X) :
    (∑ i, (block A (univ \ S) D i j)^2) +
      form (U A) (univ \ S) (fun a => D a j) =
      (col D (univ \ S) j)^2 + q*∑ a ∈ univ \ S, (D a j)^2 := by
  let L := univ \ S
  have he (a : X) (ha : a ∈ L) (b : X) (hb : b ∈ L) :
      meetOn A univ a b * (D a j * D b j) =
      D a j * D b j + (if a=b then q*(D a j)^2 else 0) - U A a b * (D a j * D b j) := by
    rw [p.gram_outside ha hb]; split
    next h => subst b; ring
    ring
  have ht (a : X) (ha : a ∈ L) :
      (∑ b ∈ L, if a=b then q*(D a j)^2 else 0) = q*(D a j)^2 := by
    rw [sum_ite_eq,ite_eq_left ha]
  have hh := sum_congr rfl (fun a ha => sum_congr rfl (he a ha))
  simp only [sum_sub_distrib,sum_add_distrib] at hh
  rw [sum_congr rfl ht,← sum_mul_sum,← col,← sq,← mul_sum] at hh
  rw [block_energy p.plain]
  unfold form
  rw [hh,sub_add_cancel]

lemma gram_limit (hd : nn D) (j : X) :
    ∑ i, (block A (univ \ S) D i j)^2 ≤
      (col D (univ \ S) j)^2 + q*∑ a ∈ univ \ S, (D a j)^2 := by
  rw [← p.gram D j]
  exact le_add_of_nonneg_right (form_nn (U_nn A) (univ \ S) (fun i => hd i j))

lemma gram_total (D : Wt X) (T : Finset X) :
    area (block A (univ \ S) D) univ T +
      (∑ j ∈ T, form (U A) (univ \ S) (fun a => D a j)) =
      (∑ j ∈ T, (col D (univ \ S) j)^2) + q*area D (univ \ S) T := by
  have hh := sum_congr (s₁:=T) rfl fun j _ => p.gram D j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  rw [area_cols,area_cols D]
  exact hh

end Settled

end Full

end
end HMY
