module

public import HMY.CandVariance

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
variable {e : ℤ}
set_option exponentiation.threshold 10000

lemma restrict_sq (g : Plain A) (T S : Finset X) :
    ∑ x ∈ S, (touch A T x)^2 = ∑ i ∈ T, ∑ j ∈ T, (#((A i ∩ A j) ∩ S):ℤ) := by
  have he (i j : X) :
      (#((A i ∩ A j) ∩ S):ℤ) = ∑ x ∈ S, ind (A i) x * ind (A j) x := by
    rw [inc_sum,inter_comm S,inter_right_comm,inter_comm _ (A j),card_inter_sum]
    rfl
  simp_rw [he]
  have hh (i : X) : ∑ j ∈ T, ∑ x ∈ S, ind (A i) x * ind (A j) x =
      ∑ x ∈ S, ind (A i) x * ∑ j ∈ T, ind (A j) x := by rw [sum_comm]; simp_rw [mul_sum]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hm : ∑ i ∈ T, ind (A i) x = touch A T x := by
    simp only [ind,sym_mem g.sym (i:=x)]
    rw [touch,card_inter_sum]
  rw [← sum_mul,hm,sq]

lemma restrict_linear (g : Plain A) (T S : Finset X) :
    ∑ x ∈ S, touch A T x = ∑ i ∈ T, (#(A i ∩ S):ℤ) := inter_swap A g.sym S T

lemma restrict_pairs (g : Plain A) (T S : Finset X) :
    ∑ x ∈ S, pairs (touch A T x) = ∑ i ∈ T, ∑ j ∈ T,
      ((#((A i ∩ A j) ∩ S):ℤ) - if i = j then (#(A i ∩ S):ℤ) else 0) := by
  have he (x : X) : pairs (touch A T x) = (touch A T x)^2 - touch A T x := by
    rw [pairs]; ring
  have hh (i : X) (hi : i ∈ T) :
      (∑ j ∈ T, if i = j then (#(A i ∩ S):ℤ) else 0) = (#(A i ∩ S):ℤ) := by
    rw [sum_ite_eq,ite_eq_left hi]
  simp_rw [he,sum_sub_distrib,restrict_sq g T S,restrict_linear g T S]
  rw [sum_congr rfl hh]

lemma rect_spec (A : Board X X) (S : Finset X) (r s : X × X) :
    (#((rectangle A r ∩ rectangle A s) ∩ (univ ×ˢ S)):ℤ) =
      (#(A r.1 ∩ A s.1):ℤ) * (#((A r.2 ∩ A s.2) ∩ S):ℤ) := by
  have he : (rectangle A r ∩ rectangle A s) ∩ (univ ×ˢ S) =
      (A r.1 ∩ A s.1) ×ˢ ((A r.2 ∩ A s.2) ∩ S) := by
    ext; simp only [rectangle,mem_inter,mem_product,mem_univ]; tauto
  rw [he,card_product,Nat.cast_mul]

lemma match_restrict (g : Plain A) {M : Finset (X × X)} (hm : Independent M) (S : Finset X) :
    ∑ z ∈ univ ×ˢ S, pairs (visitors A M z) ≤
      (∑ y ∈ S, (touch A (M.image Prod.snd) y)^2) + 3*(#(squares A):ℤ) := by
  rw [restrict_sq g, sum_image hm.2]
  simp_rw [sum_image hm.2]
  unfold visitors
  rw [restrict_pairs (rect_plain g)]
  have hl (r) (hr : r ∈ M) (s) (hs : s ∈ M) :
      (#((rectangle A r ∩ rectangle A s) ∩ (univ ×ˢ S)):ℤ) -
       (if r = s then (#(rectangle A r ∩ (univ ×ˢ S)):ℤ) else 0) ≤
        (#((A r.2 ∩ A s.2) ∩ S):ℤ) + 2*(R A r.1 s.1)^2 + (R A r.2 s.2)^2 := by
    by_cases e : r=s
    · subst s; simp
    rw [ite_eq_right e,sub_zero,rect_spec]
    have hx := R_le (G:=A) (fun h => e (hm.1 hr hs h))
    have hy := R_le (G:=A) (fun h => e (hm.2 hr hs h))
    have hy' : (#((A r.2 ∩ A s.2) ∩ S):ℤ) ≤ R A r.2 s.2 + 1 :=
      (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans hy
    have hp := pairs_nn (R A r.1 s.1)
    unfold pairs at hp
    linarith only [mul_le_mul_of_nonneg_right hx (Int.natCast_nonneg (#((A r.2 ∩ A s.2) ∩ S))),
      mul_le_mul_of_nonneg_left hy' (R_nn A r.1 s.1),
      sq_nonneg (R A r.1 s.1-R A r.2 s.2),hp,
      sq_nonneg (R A r.2 s.2),sq_nonneg (R A r.1 s.1)]
  have h := sum_le_sum fun r hr => sum_le_sum (hl r hr)
  simp only [sum_add_distrib,← mul_sum] at h
  linarith only [h,R_pull g hm.1,R_pull g hm.2]

end Full

end
end HMY
