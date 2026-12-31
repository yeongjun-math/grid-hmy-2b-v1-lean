module

public import HMY.LiftTrim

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

def liftZ (q : ℤ) (C : Board X X) := left C (pick q C)
def meets (q : ℤ) (C : Board X X) := left C (tp (pick q C))
def rem (q : ℤ) (C : Board X X) := rot C (R C) - (pick q C - tp (pick q C))

namespace Near
variable (p : Near q e C)
include p

lemma mirror_entry (i j : X) :
    liftZ q C i j ≤ liftZ q C i j * liftZ q C j i +
      ind (off (R C)) i * liftZ q C i j + ind (off (R C)) j * liftZ q C i j +
      |rot C (rem q C) i j| + |mul (W C) (R C) i j| + |mul (R C) (W C) i j| := by
  have hv := left_nn (pick_nn q C) C i j
  have hw := left_nn (pick_nn q C) C j i
  change 0 ≤ liftZ q C i j at hv
  change 0 ≤ liftZ q C j i at hw
  have ht := mul_nonneg hv hw
  have ha := abs_nonneg (rot C (rem q C) i j)
  have hb := abs_nonneg (mul (W C) (R C) i j)
  have hc := abs_nonneg (mul (R C) (W C) i j)
  by_cases h₁ : i ∈ off (R C)
  · rw [ind,ite_eq_left h₁,one_mul]
    have := mul_nonneg (ind_nn (off (R C)) j) hv
    omega
  rw [ind,ite_eq_right h₁,zero_mul,add_zero]
  by_cases h₂ : j ∈ off (R C)
  · rw [ind,ite_eq_left h₂,one_mul]
    omega
  rw [ind,ite_eq_right h₂,zero_mul,add_zero]
  by_cases h : 1 ≤ liftZ q C j i
  · have := mul_le_mul_of_nonneg_left h hv
    omega
  have hh := p.rot_twice (R_sym C) i j
  rw [not_off h₁,not_off h₂] at hh
  have he : rot C (rem q C) i j =
      rot C (rot C (R C)) i j - (liftZ q C i j - liftZ q C j i) := by
    unfold rem
    rw [rot_sub,rot_sub C (pick q C)]
    have hzero : rot C (tp (pick q C)) i j = 0 := by
      simp [rot,left,tp,pick_zero q h₁,pick_zero q h₂]
    simp only [Pi.sub_apply,hzero,sub_zero]
    rfl
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  omega

lemma z_row (i : X) : row (liftZ q C) i ≤
    (#(C i ∩ off (R C)):ℤ) * (4*(q+1)) := by
  rw [liftZ,p.left_row]
  have he : ∑ t ∈ C i, row (pick q C) t =
      ∑ t ∈ C i ∩ off (R C), row (pick q C) t := by
    symm
    apply sum_subset inter_subset_left
    intro t ht hn
    exact sum_eq_zero fun _ _ => pick_zero q (fun h => hn (mem_inter.mpr ⟨ht,h⟩)) _
  rw [he]
  exact isum_hi fun t _ => p.keep_four t

lemma z_col (j : X) : ∑ i, liftZ q C i j ≤ (q+1)*80 := by
  rw [liftZ,p.left_col]
  exact mul_le_mul_of_nonneg_left (p.pick_cap j) (by have := p.pos; omega)

lemma z_mass : wt (liftZ q C) = (q+1) * wt (pick q C) := by
  unfold wt liftZ
  simp_rw [p.left_row]
  exact p.sum_left _

lemma z_transpose :
    (∑ i, ∑ j, liftZ q C i j * liftZ q C j i) =
    ∑ j, ∑ i, meets q C j i * meets q C i j := by
  have he (i : X) : ∑ j, liftZ q C i j * liftZ q C j i =
      ∑ t, pick q C t i * load C (meets q C t) i := by
    have h := load_swap C (fun t => pick q C t i) (liftZ q C i)
    rw [p.sym] at h
    refine h.trans ?_
    apply sum_congr rfl
    intro t _
    have hh : load C (liftZ q C i) t = load C (meets q C t) i := by
      unfold load liftZ meets left tp
      rw [sum_comm]
    rw [hh]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have h := load_swap C (meets q C j) (pick q C j)
  rw [p.sym] at h
  exact h


lemma z_first :
    ∑ i, ∑ j, ind (off (R C)) i * liftZ q C i j ≤ 160*e*q^2 := by
  simp_rw [← mul_sum]
  rw [inc_sum,univ_inter]
  apply le_trans (sum_le_sum fun i _ => p.z_row i)
  rw [← sum_mul]
  have hh := mul_le_mul_of_nonneg_right p.err_inside (show 0 ≤ 4*(q+1) by have := p.pos; omega)
  linarith only [hh,mul_le_mul_of_nonneg_left p.k_lt
    (show 0 ≤ e*q by have := p.base; have := p.pos; positivity)]

lemma z_second :
    ∑ i, ∑ j, ind (off (R C)) j * liftZ q C i j ≤ 800*e*q^2 := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [inc_sum,univ_inter]
  apply le_trans (isum_hi fun j _ => p.z_col j)
  have hh := mul_le_mul_of_nonneg_right p.err_count (show 0 ≤ (q+1)*80 by have := p.pos; omega)
  linarith only [hh,p.eq2,mul_le_mul_of_nonneg_left p.k_lt p.pos.le]

lemma z_rem : vol (rot C (rem q C)) ≤ 240000*e*q^2 := by
  have hh := p.vol_rot (rem q C)
  have hv : vol (rem q C) ≤ 60000*e*q := p.total_error
  have hq := p.pos
  have he := p.base
  have he' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*(q+1) by positivity)
  linarith only [hh,he',mul_le_mul_of_nonneg_left p.k_lt (show 0 ≤ e*q by positivity)]

lemma wr_vol : vol (mul (W C) (R C)) + vol (mul (R C) (W C)) ≤ 128*e*q^2 := by
  have hr (i : X) : size (R C) i ≤ 4 := by
    rw [nn.size_eq (R_nn C)]
    exact p.maxR _
  have h₁ := isum_hi (s:=univ) fun i _ => mul_size (p.W_bound i) hr
  have h₂ := isum_hi (s:=univ) fun i _ => mul_size (hr i) p.W_bound
  rw [card_univ,p.order] at h₁ h₂
  unfold vol
  have ht : q+1 ≤ q^2 := by nlinarith [p.large]
  linarith only [h₁,h₂,ht,p.eq2]

/-- A lower bound for the mass carried by reciprocal intersections. -/
lemma reciprocity : (q+1) * wt (pick q C) - 10^6*e*q^2 ≤
    ∑ j, ∑ i, meets q C j i * meets q C i j := by
  have hh := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => p.mirror_entry i j
  simp only [sum_add_distrib] at hh
  rw [p.z_transpose] at hh
  have h₁ := p.z_mass
  have h₂ := p.z_rem
  have h₃ := p.wr_vol
  unfold vol size at h₂ h₃
  change (∑ i, ∑ j, liftZ q C i j) = _ at h₁
  have ht : 0 ≤ e*q^2 := by have := p.base; positivity
  linarith only [hh,h₁,h₂,h₃,p.z_first,p.z_second,ht]

end Near

end Lift

end
end HMY
