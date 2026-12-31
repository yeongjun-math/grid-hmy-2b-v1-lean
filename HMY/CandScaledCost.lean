module

public import HMY.CandRowBound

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


namespace Jump
variable (p : Jump q r d e)
include p

lemma product_cap {u v : ℤ} {i : ℕ} (hi : i < 20) (hv : 0 ≤ v)
    (hh : u^2 ≤ r^i*d*q*v^2) : 100*u ≤ e*v := by
  apply cs_root (mul_nonneg p.ep.le hv)
  linarith only [hh,mul_le_mul_of_nonneg_right (p.space hi) (sq_nonneg v),sq_nonneg u]
lemma product_cap₂ {u : ℤ} {i : ℕ} (hi : i < 20) (hh : u^2 ≤ r^i*d*q^5) :
    100*u ≤ e*q^2 := by
  apply p.product_cap hi (sq_nonneg q)
  linarith only [hh]
lemma product_cap₃ {u : ℤ} {i : ℕ} (hi : i < 20) (hh : u^2 ≤ r^i*d*q^7) :
    100*u ≤ e*q^3 := by
  apply p.product_cap hi (pow_pos p.qp 3).le
  linarith only [hh]
lemma product_cap₄ {u : ℤ} {i : ℕ} (hi : i < 20) (hh : u^2 ≤ r^i*d*q^9) :
    100*u ≤ e*q^4 := by
  apply p.product_cap hi (pow_pos p.qp 4).le
  linarith only [hh]
lemma more₂ {i : ℕ} (hi : i < 20) : 10^6*r^i*d*q^2 ≤ e*q^2 :=
  mul_le_mul_of_nonneg_right (p.gain hi) (sq_nonneg q)
lemma more₃ {i : ℕ} (hi : i < 20) : 10^6*r^i*d*q^3 ≤ e*q^3 :=
  mul_le_mul_of_nonneg_right (p.gain hi) (pow_pos p.qp _).le
lemma more₄ {i : ℕ} (hi : i < 20) : 10^6*r^i*d*q^4 ≤ e*q^4 :=
  mul_le_mul_of_nonneg_right (p.gain hi) (pow_pos p.qp _).le
lemma raise_cost {a : ℤ} {i j : ℕ}
    (hh : 0 ≤ a) : 10^6*(r^i*a*q^j) ≤ r^(i+1)*a*q^j := by
  rw [pow_succ r i]
  linarith only [mul_le_mul_of_nonneg_right p.big
    (show 0 ≤ r^i*a*q^j by have := p.rp; have := p.qp; positivity)]

end Jump

end Full

end
end HMY
