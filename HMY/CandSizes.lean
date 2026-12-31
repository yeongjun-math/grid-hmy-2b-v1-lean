module

public import HMY.CandImpossible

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

lemma root_available (hq : 10^12 ≤ q) : ∃ n, Root q n := by
  let m := q.toNat.sqrt
  have low : 1000000 ≤ m := Nat.le_sqrt.mpr (by omega)
  have upper : (m:ℤ)*m ≤ q := by
    have h : m*m ≤ q.toNat := Nat.sqrt_le _
    exact (show (m:ℤ)*m ≤ (q.toNat:ℤ) by exact_mod_cast h).trans (by omega)
  have lower : q.toNat < (m+1)^2 := Nat.lt_succ_sqrt' _
  refine ⟨(m:ℤ)+1,⟨by omega,?_,?_⟩⟩
  · have h : (q.toNat:ℤ) < ((m:ℤ)+1)^2 := by exact_mod_cast lower
    omega
  have h : 1000000 ≤ (m:ℤ) := by exact_mod_cast low
  linarith only [h,upper,mul_le_mul_of_nonneg_right h (show 0 ≤ (m:ℤ) from by omega)]

lemma first_scale {w : ℤ} (hr : 10^6 ≤ r) (hw : 1 ≤ w) :
    ∃ u : ℤ, 1 ≤ u ∧ ∃ m : ℤ, ∀ q : ℤ, m ≤ q →
      ∃ d, Window q r d ∧ q ≤ u*d ∧ r^20*w^2*d ≤ q := by
  have hr' : 0 < r := by omega
  let u := 2*r^20*w^2
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,hu,max u (r^20*u^2),?_⟩
  intro q hq
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  let d := q/u+1
  have h : 0 < q := hu.trans_le h₁
  have hd : 0 < d := by unfold d; have := Int.ediv_nonneg h.le hu.le; omega
  have hi : q ≤ u*d := by unfold d; linarith only [Int.lt_ediv_add_one_mul_self q hu]
  have lo : r^20*w^2*d ≤ q := by
    have hh : u*d ≤ 2*q := by
      unfold d
      linarith only [Int.ediv_mul_le q hu.ne',h₁]
    unfold u at hh
    linarith only [hh]
  refine ⟨d,⟨hr,h,hd,?_,?_⟩,hi,lo⟩
  · have hs : 1 ≤ w^2 := one_le_pow₀ hw
    linarith only [lo,mul_le_mul_of_nonneg_right hs (show 0 ≤ r^20*d by positivity)]
  apply (mul_le_mul_iff_right₀ (pow_pos hu 2)).mp
  linarith only [mul_le_mul_of_nonneg_right h₂ h.le,pow_le_pow_left₀ h.le hi 2]

lemma next_scale {w : ℤ} (p : Window q r d) (h : Window q r e)
    (hw : q ≤ w*e) (hu : r^20*w^2*d ≤ q) : Jump q r d e := by
  have hd := p.dp
  refine ⟨p,h,?_⟩
  apply (mul_le_mul_iff_right₀ p.qp).mp
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.qp.le hw 2)
    (show 0 ≤ r^20*d by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right hu (sq_nonneg e)]

end Full

end
end HMY
