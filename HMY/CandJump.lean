module

public import HMY.CandWindow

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

lemma qp : 0 < q := p.early.qp
lemma rp : 0 < r := p.early.rp
lemma dp : 0 < d := p.early.dp
lemma ep : 0 < e := p.late.dp
lemma big : 10^6 ≤ r := p.early.large

lemma space {i : ℕ} (hi : i < 20) : 10^6*r^i*d*q ≤ e^2 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.early.raise hi)
    p.dp.le) p.qp.le).trans p.allow
lemma gain {i : ℕ} (hi : i < 20) : 10^6*r^i*d ≤ e := by
  apply (mul_le_mul_iff_left₀ p.qp).mp
  linarith only [p.space hi,mul_le_mul_of_nonneg_left p.late.le p.ep.le]
lemma small : 10^6*d ≤ e := by simpa using p.gain (i:=0) (by decide)
lemma strict : d ≤ e := by have := p.small; have := p.dp; omega
lemma slack : 10^6*d*q ≤ e^2 := by simpa using p.space (i:=0) (by decide)
lemma reserve : d*q ≤ e^2 := by
  linarith only [mul_pos p.dp p.qp,p.slack]
lemma bound_sq {u : ℤ} {i : ℕ} (hi : i < 20) (h : u^2 ≤ r^i*d*q) :
    100*u ≤ e := by
  apply cs_root p.ep.le
  linarith only [h,p.space hi,sq_nonneg u]
lemma scaled {u : ℤ} {i : ℕ} (hi : i < 20) (h : u^2 ≤ r^i*d*q^3) :
    100*u ≤ e*q := by
  apply cs_root (mul_nonneg p.ep.le p.qp.le)
  linarith only [h,mul_le_mul_of_nonneg_right (p.space hi) (sq_nonneg q),sq_nonneg u]
lemma scaled_root {u : ℤ} {i : ℕ} (hi : i < 20) (hn : Root q n)
    (h : u^2 ≤ r^i*d*q^2) : 100*u ≤ e*n := by
  apply cs_root (by have := p.ep; have := hn.pos; positivity)
  linarith only [h,mul_le_mul_of_nonneg_right (p.space hi) p.qp.le,
    mul_le_mul_of_nonneg_left hn.low (sq_nonneg e),sq_nonneg u]

lemma after {b : ℤ} (h : Jump q r e b) : Jump q r d b := by
  refine ⟨p.early,h.late,?_⟩
  have hd := mul_le_mul_of_nonneg_left p.strict (sq_nonneg (r^10))
  linarith only [h.allow,mul_le_mul_of_nonneg_right hd p.qp.le]

lemma more {i : ℕ} (hi : i < 20) : 10^6*r^i*d*q ≤ e*q :=
  mul_le_mul_of_nonneg_right (p.gain hi) p.qp.le

end Jump

end Full

end
end HMY
