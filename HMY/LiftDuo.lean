module

public import HMY.LiftExact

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

def repeated (C : Board X X) := univ.filter fun i => ∃ j, 2 ≤ R C i j

structure Ends (q : ℤ) (C : Board X X) (s : X) : Prop where
  even : 2 ∣ q
  lone : ∀ i, i ∈ C i ↔ i = s
  low : 39*q ≤ 10 * ∑ i, (2 - errors C i)
  high : 10 * ∑ i, (2 - errors C i) ≤ 41*q
  few : 100*(#(repeated C):ℤ) ≤ q

namespace Tight
variable (p : Tight q C)
include p

lemma commute_other (hc : rot C M = 0) (hr : ∀ i, row M i = 2) (hm : Sym M) :
    Twin.Mix (M-W C) M := by
  intro i j
  have h := p.rot_twice hm i j
  have hz : rot C (rot C M) i j = 0 := by rw [hc]; simp [rot,left]
  rw [hz,hr,hr] at h
  have he : mul (W C) M i j = mul (W C) M j i := by
    rw [(W_sym C).mul_swap hm j i]
    omega
  have ha (i j : X) : ∑ t, (M - W C) i t * M j t =
      mul M M i j - mul (W C) M i j := by
    unfold mul
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    simp_rw [hm _ j]
  have hb : ∑ t, M i t * (M - W C) j t =
      ∑ t, (M - W C) j t * M i t := sum_congr rfl fun _ _ => mul_comm _ _
  rw [hb,ha,ha,hm.mul_swap hm i j,he]

lemma complete (hd : Close q C D) (hl : ∀ i j, R C i j ≤ D i j) :
    ∃ M, Twin.Layer C M ∧ Twin.Layer C (M-W C) ∧ Twin.Mix (M-W C) M := by
  obtain ⟨B,bs,hb,hz⟩ := p.adjust hd
  let M := D+B
  let S := shield q C D
  have hs := p.shield_card hd
  have hm : Sym M := hd.sym.add bs
  have he (i j : X) (h : i ∉ S ∨ j ∉ S) : M i j = D i j := by
    simp only [M,Pi.add_apply,hb _ _ h,add_zero]
  have hr (i : X) (h : i ∉ S) : row D i = 2 := p.outside_row h
  have hn : nn D := fun i j => (R_nn C i j).trans (hl i j)
  obtain ⟨red,hred⟩ := p.finish_one hs hn hd.bound hm he hr hz
  have hp : nn (D - W C) := by
    intro i j
    simp only [Pi.sub_apply,W_apply]
    have := U_nn C i j
    have := hl i j
    omega
  have ht (i : X) : size (D-W C) i ≤ 4 := by
    rw [hp.size_eq,row_sub,p.sum_W,sub_zero,← hn.size_eq]
    exact hd.bound i
  have h₁ (i j : X) (h : i ∉ S ∨ j ∉ S) : (M-W C) i j = (D-W C) i j := by
    rw [Pi.sub_apply,Pi.sub_apply,he _ _ h]
    rfl
  have h₂ (i : X) (h : i ∉ S) : row (D-W C) i = 2 := by
    rw [row_sub,p.sum_W,hr i h,sub_zero]
  have h₃ : Supported S (rot C (M-W C)) := by
    intro i j h
    rw [rot_sub,Pi.sub_apply,Pi.sub_apply,p.comm,hz _ _ h,sub_zero]
  obtain ⟨blue,_⟩ := p.finish_one hs hp ht (hm.sub (W_sym C)) h₁ h₂ h₃
  exact ⟨M,red,blue,p.commute_other hred red.total hm⟩

lemma contradict (u : Ends q C s) (hd : Close q C D) (hl : ∀ i j, R C i j ≤ D i j) :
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
  have hp : Twin.Duo q C s (M-W C) M := by
    refine ⟨p.large,u.even,p.order,p.deg,p.sym,u.lone,blue,red,hm,?_,?_,?_,?_,?_⟩
    · intro i
      simp only [Pi.sub_apply,W_diag,sub_zero]
    · intro i j hn
      rw [p.co,ite_eq_right hn]
      simp only [Pi.sub_apply]
      ring
    · simp_rw [he]
      exact u.low
    · simp_rw [he]
      exact u.high
    · have hs : Twin.exc (M-W C) M ⊆ repeated C := by
        intro i hi
        obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
        simp only [Pi.sub_apply,W_apply] at hj
        have := U_nn C i j
        exact mem_filter.mpr ⟨mem_univ _,j,by omega⟩
      have := card_le_card hs
      have := u.few
      omega
  exact hp.impossible

end Tight

end Lift

end
end HMY
