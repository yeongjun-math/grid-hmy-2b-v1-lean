module

public import HMY.LiftMixed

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

namespace Tight
variable (p : Tight q C)
include p

lemma budget_entry (T : Finset X) (a b : X) :
    mul (R C) (U C) a b * ∑ x ∈ C a ∩ C b, (1 + 4 * ind T x) ≤
    5 * mul (R C) (U C) a b + 20*(R C a b * ∑ x ∈ C a ∩ C b, ind T x) := by
  by_cases h : a = b
  · subst b; simp [p.comp_diag]
  let t := ∑ x ∈ C a ∩ C b, ind T x
  have ht : 0 ≤ t := sum_nonneg fun _ _ => ind_nn _ _
  have he : t ≤ (#(C a ∩ C b):ℤ) := by
    have := isum_hi (s := C a ∩ C b) (fun x _ => ind_le T x)
    unfold t
    omega
  have hr := R_nn C a b
  have hu : ∑ x ∈ C a ∩ C b, (1 + 4 * ind T x) ≤ 5 + 5*(R C a b * t) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    change _ + 4*t ≤ _
    by_cases hz : t = 0
    · rw [hz]; have := p.code h; omega
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hr
    have hv := R_le (G:=C) h
    omega
  obtain ⟨h₁,h₂⟩ := p.comp_le a b
  have h3 := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hr ht)
  unfold t at *
  linarith only [h3,mul_le_mul_of_nonneg_left hu h₁]

/-- Count every mixed pair with multiplicity five on the exceptional rows
and once elsewhere. Only a second witness in an exceptional row incurs a cost. -/
lemma budget (T : Finset X) :
    wt (mixed C) + 4 * ∑ i ∈ T, row (mixed C) i ≤
      5 * ∑ i, (errors C i)^2 + 1280*(#T:ℤ) := by
  have h := sum_le_sum (s:=univ) fun a _ =>
    sum_le_sum (s:=univ) fun b _ => p.budget_entry T a b
  rw [← p.count_inter] at h
  conv_rhs at h => simp only [sum_add_distrib,← mul_sum]
  rw [← p.count_inter] at h
  have he : ∑ x, ind T x * box C (R C) x ≤ (#T:ℤ)*64 := by
    rw [inc_sum,univ_inter]
    exact isum_hi fun i _ => p.box_le i
  have hh : ∑ x, (1 + 4 * ind T x) * box C (mul (R C) (U C)) x =
      wt (mixed C) + 4 * ∑ i ∈ T, row (mixed C) i := by
    simp_rw [p.mixed_box,add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [inc_sum,univ_inter]
    rfl
  have hw : ∑ i, ∑ j, mul (R C) (U C) i j = ∑ i, errors C i ^ 2 := p.comp_weight
  rw [hh,hw] at h
  linarith only [h,he]

lemma row_mass (i : X) : row (positive C) i = (q+1)*(2-errors C i) +
    (∑ t ∈ C i, (errors C t-2)) + ∑ t, positive C t i := by
  have ht (j : X) : rot C (R C) i j = positive C i j - positive C j i := by
    unfold positive plus
    rw [skew C _ j i]
    omega
  have hh := p.rot_row (R_sym C) i
  have he : row (rot C (R C)) i = row (positive C) i - ∑ t, positive C t i := by
    unfold row
    simp_rw [ht,sum_sub_distrib]
  rw [he] at hh
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,p.deg]
  change _ = (∑ x ∈ C i, errors C x) - (q + 1) * errors C i at hh
  linarith only [hh]

end Tight

end Lift

end
end HMY
