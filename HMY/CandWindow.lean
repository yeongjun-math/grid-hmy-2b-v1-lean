module

public import HMY.CandEither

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

/-- A tolerance d for exceptional vertices. All quantities are integers.
The factor r absorbs fixed constants and the size of an initial cover. -/
structure Window (q r d : ℤ) : Prop where
  large : 10^6 ≤ r
  qp : 0 < q
  dp : 0 < d
  hi : r^20*d ≤ q
  lo : r^20*q ≤ d^2

structure Jump (q r d e : ℤ) : Prop where
  early : Window q r d
  late : Window q r e
  allow : r^20*d*q ≤ e^2

/-- An upper integer approximation of the square root. -/
structure Root (q n : ℤ) : Prop where
  pos : 1 ≤ n
  low : q ≤ n^2
  high : 10000*n^2 ≤ 10001*q

namespace Window
variable (p : Window q r d)
include p

lemma rp : 0 < r := by have := p.large; omega
lemma r1 : 1 ≤ r := p.rp
lemma d1 : 1 ≤ d := p.dp

lemma raise {i : ℕ} (hi : i < 20) : 10^6*r^i ≤ r^20 := by
  have hr := p.rp
  have h := pow_le_pow_right₀ p.r1 (show i+1 ≤ 20 by omega)
  rw [pow_succ] at h
  linarith only [h,mul_le_mul_of_nonneg_left p.large (show 0 ≤ r^i by positivity)]

lemma tiny {i : ℕ} (hi : i < 20) : 10^6*r^i*d ≤ q :=
  (mul_le_mul_of_nonneg_right (p.raise hi) p.dp.le).trans p.hi

lemma deep {i : ℕ} (hi : i < 20) : 10^6*r^i*q ≤ d^2 :=
  (mul_le_mul_of_nonneg_right (p.raise hi) p.qp.le).trans p.lo

lemma small : 10^6*d ≤ q := by simpa using p.tiny (i:=0) (by decide)
lemma wide : 10^6*q ≤ d^2 := by simpa using p.deep (i:=0) (by decide)
lemma le : d ≤ q := by have := p.small; have := p.dp; omega
lemma sq : q ≤ d^2 := by have := p.wide; have := p.qp; omega

lemma room {i : ℕ} (hi : i < 20) : 10^6*r^i ≤ d := by
  have hr := p.rp
  apply (mul_le_mul_iff_left₀ p.dp).mp
  linarith only [p.deep hi,
    mul_le_mul_of_nonneg_left p.le (show 0 ≤ r^i by positivity)]
lemma room₁ : 10^6*r ≤ d := by simpa using p.room (i:=1) (by decide)
lemma room₂ : 10^6*r^2 ≤ d := p.room (by decide)
lemma room₃ : 10^6*r^3 ≤ d := p.room (by decide)

lemma root (hn : Root q n) : n ≤ d := by
  apply cs_root p.dp.le
  linarith only [hn.high,p.wide,p.qp]

lemma min_q : 10^12 ≤ q := by have := p.large; have := p.room₁; have := p.le; omega

lemma pow_d {k : ℕ} (hk : k < 20) : 10^6*r^k*d*q ≤ q^2 := by
  linarith only [mul_le_mul_of_nonneg_right (p.tiny hk) p.qp.le]

lemma cost_le {u : ℤ} {i : ℕ} (hi : i < 20) (h : u^2 ≤ r^i*q^3) :
    100*u ≤ d*q := by
  have hd := p.dp; have hq := p.qp
  apply cs_root (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right (p.deep hi) (sq_nonneg q),sq_nonneg u]

end Window

end Full

end
end HMY
