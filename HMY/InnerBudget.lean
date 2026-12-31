module

public import HMY.Exclusive

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

variable {S : Finset X} {i j u v x y : X}

def inner (G : Board X X) (S : Finset X) (i : X) := ∑ j ∈ S, R G i j
def outer (G : Board X X) (S : Finset X) (i : X) := ∑ j ∈ univ \ S, R G i j
lemma inner_nn (G : Board X X) (S : Finset X) (i : X) : 0 ≤ inner G S i :=
  sum_nonneg fun _ _ => R_nn _ _ _
lemma err_split (G : Board X X) (S : Finset X) (i : X) :
    outer G S i + inner G S i = errors G i := sum_sdiff (subset_univ S)

lemma inner_square (g : Plain G) (S : Finset X) :
    ∑ v, (inner G S v)^2 ≤ (#S:ℤ) * #(squares G) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (R_sq g) (Int.natCast_nonneg #S))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) (R G v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (weight_total (fun j => sq_nonneg (R G v j)) S)
    (Int.natCast_nonneg _))

lemma Good.pos (hu : Good q G S u) : 10^14 * posW q G u ≤ q := by
  have := hu.small; have := le_abs_self (f q G u); have := abs_nonneg (f q G u)
  unfold posW
  omega

namespace Screen
variable (a : Screen q h m w G S)
include a

lemma external (hu : Good q G S u) (hv : v ∉ S) :
    q*R G u v ≤ 10^14*(1+2*(#S:ℤ)+|f q G u|)*|f q G v| := by
  rw [flip_R G u v]
  have hq := a.scale.large
  by_cases hr : 0 < R G v u
  · have b := a.clear v hv
    have hi := a.good_ineq hu hr
    have h1 := mul_le_mul_of_nonneg_right (a.good_size hu) hr.le
    have h2 := mul_le_mul_of_nonneg_left (dist_clear a.scale b).2
      (show 0 ≤ R G v u + 1 by omega)
    have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ R G v u from hr) a.scale.qp.le
    linarith only [hi,h1,h2,h3,a.shifted u v,b.room,b.er,a.hi,hq]
  · rw [show R G v u = 0 by have := R_nn G v u; omega,mul_zero]
    positivity

lemma outer_bound (hu : Good q G S u) :
    outer G S u ≤ 10^18 * (1+2*(#S:ℤ)+|f q G u|) := by
  have he := sum_le_sum (s:=univ \ S) fun v hv => a.external hu (mem_sdiff.mp hv).2
  rw [← mul_sum,← mul_sum,← outer] at he
  have ht := (weight_total (fun i => abs_nonneg (f q G i)) (univ \ S)).trans a.toDense.mass
  apply le_of_mul_le_mul_left _ a.scale.qp
  linarith only [he,mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 10^14*(1+2*(#S:ℤ)+|f q G u|))]

lemma outer_q (hu : Good q G S u) : outer G S u ≤ 10^19*q := by
  have := a.outer_bound hu
  have := a.size_small
  have := hu.small
  have := a.scale.qp
  omega

lemma internal (hu : Good q G S u) (hv : Good q G S v) :
    q*R G v u ≤ 10^21*q + 2*inner G S v + 4*(#S:ℤ)*|f q G v| + 2*|f q G u| *|f q G v| := by
  have hq := a.scale.large
  have hi := inner_nn G S v
  have ht := a.outer_q hv
  have hp : cp q G v ≤ 10000*q := (weight_total (pos_nn q G) _).trans a.toDense.positive
  by_cases hr : 0 < R G v u
  · have hh := a.good_ineq hu hr
    have hl := mul_le_mul_of_nonneg_right (a.good_size hu) hr.le
    have hm := mul_le_mul_of_nonneg_left hv.pos (show 0 ≤ R G v u + 1 by omega)
    have hn := mul_le_mul_of_nonneg_left (show 1 ≤ R G v u from hr) a.scale.qp.le
    have he := err_split G S v
    linarith only [hh,hl,hm,hn,a.shifted u v,ht,hp,he,hi,hq,a.hi,hv.small,
      show 0 ≤ (#S:ℤ)*|f q G v| by positivity,
      show 0 ≤ |f q G u| *|f q G v| by positivity]
  · rw [show R G v u = 0 by have := R_nn G v u; omega,mul_zero]
    positivity

end Screen

lemma four_squares {r a b c d : ℤ} (hr : 0 ≤ r) (h : r ≤ a+b+c+d) :
    r^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  have he := sq_le_sq' (by omega : -(a+b+c+d) ≤ r) h
  linarith only [he,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),
    sq_nonneg (b-d),sq_nonneg (c-d)]

lemma inner_pair {r a b c d s : ℤ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : r ≤ 10^21*q+2*a+4*s*c+2*d*c) (h2 : r ≤ 10^21*q+2*b+4*s*d+2*c*d) :
    r^2 ≤ 10^44*(q^2 + a^2 + b^2 + s^2*c*d + c^2*d^2) := by
  have hnn : 0 ≤ s^2*c*d := mul_nonneg (mul_nonneg (sq_nonneg _) hc) hd
  have hpp : 0 ≤ c^2*d^2 := by positivity
  rcases le_total c d with hh|hh
  · linarith only [four_squares hr h1, mul_le_mul_of_nonneg_left hh
      (mul_nonneg (sq_nonneg s) hc),sq_nonneg a,sq_nonneg b,sq_nonneg q,hnn,hpp]
  · linarith only [four_squares hr h2, mul_le_mul_of_nonneg_left hh
      (mul_nonneg (sq_nonneg s) hd),sq_nonneg a,sq_nonneg b,sq_nonneg q,hnn,hpp]

lemma Screen.square_pair (a : Screen q h m w G S) (hv : Good q G S v) (hu : Good q G S u) :
    q^2*(R G v u)^2 ≤ 10^44*(q^2 + (inner G S v)^2 + (inner G S u)^2 +
      (#S:ℤ)^2*|f q G v| *|f q G u| + |f q G v|^2*|f q G u|^2) := by
  rw [← mul_pow]
  apply inner_pair (mul_nonneg a.scale.qp.le (R_nn _ _ _)) (abs_nonneg _) (abs_nonneg _)
    (a.internal hu hv)
  rw [flip_R]
  exact a.internal hv hu


end Removal

end
end HMY
