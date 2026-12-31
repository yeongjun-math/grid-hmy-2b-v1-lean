module

public import HMY.TrioPeak
public import HMY.CandShort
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

namespace Tight
variable (p : Tight q C)
include p
lemma contradict_three (heven : 2 ∣ q) (hlp : #(loops C) ≤ 3)
    (hlow : 39*q ≤ 10 * ∑ i, (2 - errors C i))
    (hhigh : 10 * ∑ i, (2 - errors C i) ≤ 41*q)
    (hf : 100*(#(repeated C):ℤ) ≤ q) (hd : Close q C D) (hl : ∀ i j, R C i j ≤ D i j) :
    False := by
  obtain ⟨M,red,blue,hm⟩ := p.complete hd hl
  have he (i : X) : Twin.same (M-W C) M i = 2 - errors C i := by
    have hh (j : X) : Twin.cap (M-W C) M i j = M i j - R C i j := by
      simp only [Twin.cap,Pi.sub_apply,W_apply]
      have := R_nn C i j
      have := U_nn C i j
      rcases mul_eq_zero.mp (R_U C i j) with h|h <;> omega
    unfold Twin.same
    simp_rw [hh,sum_sub_distrib,red.total,errors]
  have hp : Twin.Trio q C (M-W C) M := by
    refine ⟨p.large,heven,p.order,p.deg,p.sym,hlp,blue,red,hm,?_,?_,?_,?_,?_⟩
    · intro i
      simp only [Pi.sub_apply,W_diag,sub_zero]
    · intro i j hn
      rw [p.co,ite_eq_right hn]
      simp only [Pi.sub_apply]
      ring
    · simp_rw [he]
      exact hlow
    · simp_rw [he]
      exact hhigh
    · have hs : Twin.exc (M-W C) M ⊆ repeated C := by
        intro i hi
        obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
        simp only [Pi.sub_apply,W_apply] at hj
        have := U_nn C i j
        exact mem_filter.mpr ⟨mem_univ _,j,by omega⟩
      have := card_le_card hs
      have := hf
      omega
  exact hp.impossible

end Tight

namespace Near
variable (p : Near q e C)
include p

theorem impossible_three (h : 2 ∣ q) (hl : #(loops C) ≤ 3)
    (hf : 100*(#(repeated C):ℤ) ≤ q) : False := by
  apply p.contradict_three h hl _ _ hf p.near_close
  · intro i j
    rw [Pi.add_apply,Pi.add_apply]
    exact le_add_of_nonneg_right (record_nn q C _ _)
  · linarith only [p.deficit_low,p.base,p.small]
  · linarith only [p.deficit_high,p.base,p.small]

end Near

end Lift

end
end HMY
