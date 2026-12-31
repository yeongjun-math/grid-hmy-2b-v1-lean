module

public import HMY.RareRows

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

lemma burden_nn (G : Board X X) (x y : X) : 0 ≤ burden G x y :=
  sum_nonneg fun _ _ => R_nn _ _ _

lemma burden_ge (G : Board X X) {x y u : X} (hu : u ∈ G x) :
    R G y u ≤ burden G x y := single_le_sum (fun _ _ => R_nn _ _ _) hu

lemma not_missed {v u : X} (hr : 0 < R G v u) : u ∉ miss G v := by
  rw [mem_miss]
  intro h
  have := (pos_R.mp hr).2
  rw [h.2,card_empty] at this
  omega

lemma full_via (g : Plain G) {v u : X} (hr : 0 < R G v u) :
    ∑ x ∈ G u, (#(miss G v ∩ G x):ℤ) ≤ (#(miss G v):ℤ) + errors G u := by
  rw [via_count g]
  have hi (y : X) (hy : y ∈ miss G v) :
      (#(G y ∩ G u):ℤ) ≤ 1 + R G u y := by
    have hn : y ≠ u := fun h => not_missed hr (h ▸ hy)
    rw [inter_comm,add_comm]
    exact R_le hn.symm
  have he := sum_le_sum hi
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (add_le_add le_rfl (weight_total (R_nn G u) _))

lemma one_middle (g : Plain G) (q : ℤ) (v u x : X) {z : ℤ} (hx : x ∈ G u)
    (hz : 0 ≤ z) (hf : f q G x ≤ z ∨ f q G v + R G v u ≤ z) :
    f q G v + R G v u - z - (if x ∈ G v then posW q G v else 0) - burden G v x ≤
      (#(miss G v ∩ G x):ℤ) := by
  have h1 := walk_signed g q v x
  have h2 := burden_ge G (y:=v) (g.flip hx)
  have h3 := burden_nn G v x
  have h4 : f q G v ≤ posW q G v := le_max_left _ _
  by_cases h : x ∈ G v <;> simp only [h,ite_true,ite_false] at * <;> omega

lemma middle_sum (g : Plain G) (sz : (Fintype.card X:ℤ)=q^2+q+1+h)
    {v u : X} (hr : 0 < R G v u) {T : Finset X} (ht : T ⊆ G u)
    (p : X → ℤ) (hp : ∀ x ∈ T, 0 ≤ p x)
    (hf : ∀ x ∈ T, f q G x ≤ p x ∨ f q G v + R G v u ≤ p x)
    {L : ℤ} (hl : ∑ x ∈ T, (#(miss G v ∩ G x):ℤ) ≤ (#(miss G v):ℤ) + L) :
    (#T:ℤ)*R G v u ≤ h + cp q G v + errors G v + L + (q-#T)*f q G v +
      (∑ x ∈ T, p x) + (R G v u+1)*posW q G v + ∑ x ∈ T, burden G v x := by
  have hs := (sum_le_sum fun x hx => one_middle g q v u x (ht hx) (hp x hx) (hf x hx)).trans hl
  have hh : ∑ x ∈ T, (if x ∈ G v then posW q G v else 0) =
      (#(G v ∩ T):ℤ) * posW q G v := by
    rw [card_inter_sum,sum_mul]
    simp [ite_mul]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hh,
    signed_degree g sz] at hs
  have hp' : (#(G v ∩ T):ℤ) ≤ R G v u+1 := by
    rw [← R_eq hr]
    exact Int.ofNat_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) ht))
  linarith only [hs,c_upper g.sym q v,mul_le_mul_of_nonneg_right hp' (pos_nn q G v)]

lemma clip_case (q w : ℤ) (G : Board X X) {v u : X} (hr : 0 < R G v u)
    (hv : Clear q w G v) (x : X) : f q G x ≤ R G v u * clip q w G x ∨
        f q G v + R G v u ≤ R G v u * clip q w G x := by
  have hr1 : 1 ≤ R G v u := hr
  by_cases hx : posW q G x ≤ w^6+1
  · left
    rw [clip,min_eq_left hx]
    have hl : f q G x ≤ posW q G x := le_max_left _ _
    linarith only [hl,mul_le_mul_of_nonneg_right hr1 (pos_nn q G x)]
  · right
    rw [clip,min_eq_right (by omega : w^6+1 ≤ posW q G x)]
    have hf := (le_abs_self _).trans hv.small
    have he : 0 ≤ w^6 := by positivity
    linarith only [hf,mul_le_mul_of_nonneg_right hr1 he]

lemma dist_clear (d : Phase q m w) {v : X} (a : Clear q w G v) :
    10^14 * |f q G v| ≤ q ∧ 10^14 * posW q G v ≤ q := by
  have hd := d.qd
  have hw : 1 ≤ w^6 := one_le_pow₀ d.wp
  have ht : w^6 ≤ (w^6)^2 := by nlinarith only [hw]
  have hf := a.small
  have hu := le_abs_self (f q G v)
  unfold posW
  omega

lemma cross_clear (d : Phase q m w) {v u : X} (a : Clear q w G v) (b : Clear q w G u) :
    10^14 * ((f q G u-1) * f q G v) ≤ 2*q := by
  have he : f q G u * f q G v ≤ (w^6)^2 := by
    rw [sq]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul b.small a.small (abs_nonneg _) (by positivity)
  have ht := (dist_clear d a).1
  have hf := neg_le_abs (f q G v)
  have hd := d.qd
  have hq := d.qp
  linarith only [he,ht,hf,hd,hq]

lemma spent (g : Plain G) (sz : (Fintype.card X:ℤ)=q^2+q+1+h) (hh : h ≤ 1)
    (d : Phase q m w) {v u : X} (hr : 0 < R G v u)
    (a : Clear q w G v) (b : Clear q w G u) :
    q ≤ 10^14 * expense G v u := by
  have ht := middle_sum g sz hr (Subset.refl _) (fun x => R G v u * clip q w G x)
    (fun x _ => mul_nonneg hr.le (le_min (pos_nn _ _ _) (by positivity)))
    (fun x _ => clip_case q w G hr a x) (full_via g hr)
  rw [deg_f q G u,← mul_sum,← load,← expense] at ht
  have hq := d.large
  have hr1 : 1 ≤ R G v u := hr
  have hl := mul_le_mul_of_nonneg_right b.clipped hr.le
  have hv := (dist_clear d a).2
  have hu := (dist_clear d b).1
  have hp := mul_le_mul_of_nonneg_left hv (show 0 ≤ R G v u + 1 by omega)
  have ht' := mul_le_mul_of_nonneg_right
    (show 10^14 * f q G u ≤ q by have := le_abs_self (f q G u); omega) hr.le
  linarith only [ht,hl,hp,ht',a.room,a.er,b.er,cross_clear d a b,hh,hq,
    mul_le_mul_of_nonneg_left hr1 d.qp.le,hr]


end Removal

end
end HMY
