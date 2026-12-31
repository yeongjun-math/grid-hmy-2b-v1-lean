module

public import HMY.LiftRecord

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

lemma int_linear_sq (z : ℤ) : |z| ≤ z^2 := by
  by_cases h : z = 0
  · simp [h]
  have hh : 1 ≤ |z| := by rw [abs_eq_max_neg]; omega
  nlinarith [sq_abs z]

namespace Near
variable (p : Near q e C)
include p

lemma replace_cost (i : X) :
    size (pick q C - tp (left C (record q C))) i ≤
      row (pick q C) i - 2*∑ j, record q C i j * meets q C j i +
        (q+11)*row (record q C) i := by
  have h (y : X) :
      |pick q C i y - left C (record q C) y i| ≤
        pick q C i y - 2*(pick q C i y * left C (record q C) y i)
          + (left C (record q C) y i)^2 := by
    have he : (pick q C i y)^2 = pick q C i y := ind_sq _ _
    have hv := int_linear_sq (pick q C i y - left C (record q C) y i)
    linarith only [hv,he]
  apply le_trans (sum_le_sum fun y _ => h y)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,p.rec_agree]
  exact add_le_add_right (p.rec_cover i) _

lemma replace_total :
    vol (pick q C - tp (left C (record q C))) ≤ 10^9*e*q := by
  have h := sum_le_sum (s := univ) fun i _ => p.replace_cost i
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  have hr := mul_le_mul_of_nonneg_left p.record_total.2
    (show 0 ≤ q+11 by have := p.pos; omega)
  have hl := p.keep_low
  have hg := p.gathered
  unfold wt at hr hl hg
  unfold vol
  linarith only [h,hr,hl,hg,p.eq,p.e_le,p.pos]

lemma new_volume : vol (rot C (R C + record q C)) ≤ 10^10*e*q := by
  let A := pick q C - tp (left C (record q C))
  have hh : rot C (R C + record q C) = rem q C + (A-tp A) := by
    funext i j
    rw [rot_add]
    simp only [rem,A,Pi.sub_apply,Pi.add_apply,tp,rot]
    ring
  rw [hh]
  apply le_trans (vol_add _ _)
  have ha := vol_sub A (tp A)
  rw [vol_flip] at ha
  have he : vol A ≤ 10^9*e*q := p.replace_total
  have hr : vol (rem q C) ≤ 60000*e*q := p.total_error
  linarith only [ha,he,hr,p.eq,p.pos]

lemma near_close : Close q C (R C + record q C) := by
  refine ⟨(R_sym C).add (record_sym q C),p.new_size,?_,?_⟩
  · linarith only [p.new_off,p.base,p.small]
  · have h := mul_le_mul_of_nonneg_right p.small p.pos.le
    linarith only [p.new_volume,h,p.eq,p.pos]

/-- A regular board with the common-defect budget cannot have exactly one loop. -/
theorem impossible (s : X) (h : 2 ∣ q) (hl : ∀ i, i ∈ C i ↔ i=s)
    (hf : 100*(#(repeated C):ℤ) ≤ q) : False := by
  have u : Ends q C s := by
    refine ⟨h,hl,?_,?_,hf⟩
    · linarith only [p.deficit_low,p.base,p.small]
    · linarith only [p.deficit_high,p.base,p.small]
  apply p.contradict u p.near_close
  intro i j
  rw [Pi.add_apply,Pi.add_apply]
  exact le_add_of_nonneg_right (record_nn q C _ _)

end Near

end Lift

end
end HMY
