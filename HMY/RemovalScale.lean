module

public import HMY.EdgeCull

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal


/-- A step at parameter w. Here m is comparable with q / w^12.
The upper bound for the number of ordered cycles is (m w^8)^2. -/
structure Phase (q m w : ℤ) : Prop where
  big : 10^150 ≤ w
  deep : 10^30 * w^12 ≤ q
  lower : q ≤ m*w^12
  upper : m*w^12 ≤ 2*q

variable {w m : ℤ}
lemma phase_exists (hw : 10^150 ≤ w) (hd : 10^30*w^12 ≤ q) :
    ∃ m : ℤ, Phase q m w := by
  have hp : 0 < w^12 := by have : 0 < w := by omega
                           positivity
  refine ⟨q / w^12 + 1,hw,hd,le_of_lt (Int.lt_ediv_add_one_mul_self q hp),?_⟩
  rw [add_mul,one_mul]
  have := Int.ediv_mul_le q hp.ne'
  omega

namespace Phase
variable (d : Phase q m w)
include d
lemma wp : 1 ≤ w := by have := d.big; omega
lemma mpos : 1 ≤ m := by
  have := d.wp
  apply le_of_mul_le_mul_right _ (show 0 < w^12 by positivity)
  have := d.deep
  have := d.lower
  have : 0 < w^12 := by positivity
  rw [one_mul]
  omega
lemma large : 10^30 ≤ q := by
  have : 1 ≤ w^12 := one_le_pow₀ d.wp
  have := d.deep
  omega
lemma qp : 0 < q := by have := d.large; omega

lemma power {i j : ℕ} (hij : i ≤ j) : m*w^i ≤ m*w^j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d.wp hij) (by have := d.mpos; omega)

lemma absorb {i j : ℕ} (hij : i < j) : 10^150*(m*w^i) ≤ m*w^j := by
  have := d.wp; have := d.mpos
  apply le_trans _ (d.power hij)
  rw [pow_succ w i]
  linarith only [mul_le_mul_of_nonneg_left d.big (show 0 ≤ m*w^i by positivity)]

lemma small {i : ℕ} (hi : i < 12) : 10^149*(m*w^i) ≤ q := by
  have := d.absorb hi; have := d.upper; have := d.qp
  omega

lemma qd : 10^30*(w^6)^2 ≤ q := by
  rw [← pow_mul]
  exact d.deep

lemma norm {G : Board X X} (hs : w^8 * (#(squares G):ℤ) ≤ q^2) :
    (#(squares G):ℤ) ≤ (m*w^8)^2 := by
  have := d.wp; have := d.qp
  apply le_of_mul_le_mul_left _ (show 0 < w^8 by positivity)
  apply hs.trans
  convert sq_le_sq' (by have := d.lower; omega : -(m*w^12) ≤ q) d.lower using 1
  ring

lemma scaled_cost {a : ℤ} (ha : a ≤ 10^85*(m*w^11)) :
    w*a ≤ 10^86*q := by
  have := d.wp
  linarith only [mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ w), d.upper,d.qp]

lemma old_ratio : (m*w^8)^2 ≤ q * (m*w^5) := by
  have := d.wp; have := d.mpos
  have hs : 2*(m*w^11) ≤ q := by have := d.small (i:=11) (by decide); have := d.qp; omega
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ m*w^5 by positivity),
    sq_nonneg (m*w^8)]

lemma lighten_cost {a : ℤ} (ha : q*a ≤ 2*10^14*(m*w^8)^2) :
    a ≤ 10^15*(m*w^5) := by
  apply le_of_mul_le_mul_left _ d.qp
  linarith only [ha,d.old_ratio,sq_nonneg (m*w^8)]

lemma touch_cost {s : ℤ} (hn : 0 ≤ s) (hs : s ≤ 10000*w^2) :
    2*(s^2 + (m*w^8)*s) ≤ 10^9*(m*w^10) := by
  have h1 := d.wp; have h2 := d.mpos
  have ht : w^4 ≤ m*w^10 := by
    apply le_trans _ (d.power (i:=4) (by decide))
    simpa using mul_le_mul_of_nonneg_right h2 (show 0 ≤ w^4 by positivity)
  have hh := sq_le_sq' (by have : 0 ≤ w^2 := sq_nonneg w; omega : -(10000*w^2) ≤ s) hs
  linarith only [hh,ht,mul_le_mul_of_nonneg_left hs (show 0 ≤ m*w^8 by positivity),
    show 0 ≤ m*w^10 by positivity]

lemma at_scale {s : ℤ} (hs : s*(m*w^10) ≤ 10000*q) : s ≤ 10000*w^2 := by
  have := d.wp; have := d.mpos
  apply le_of_mul_le_mul_right _ (show 0 < m*w^10 by positivity)
  linarith only [hs,d.lower]

lemma fits : 10000*w^2 ≤ m*w^10 := by
  have := d.mpos; have := d.wp
  have h1 : w^2 ≤ m*w^2 := by simpa using mul_le_mul_of_nonneg_right d.mpos (sq_nonneg w)
  have := d.absorb (i:=2) (j:=10) (by decide)
  have := sq_nonneg w
  omega

lemma sroom {s : ℤ} (hs : s ≤ 10^50*(m*w^6)) : 10^20*s ≤ q := by
  have := d.small (i:=6) (by decide); have := d.qp
  omega

lemma improve {a : ℤ} (ha : a ≤ 10^180*(m*w^7)^2) :
    (2*w)^8*a ≤ q^2 := by
  have := d.wp; have := d.mpos
  have hv : 10^100*(m*w^11) ≤ q := by have := d.small (i:=11) (by decide); have := d.qp; omega
  have hm : 0 ≤ 10^100*(m*w^11) := by positivity
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (2*w)^8 by positivity),
    sq_le_sq' (by have := d.qp; omega : -q ≤ 10^100*(m*w^11)) hv,sq_nonneg q]
end Phase


end Removal

end
end HMY
