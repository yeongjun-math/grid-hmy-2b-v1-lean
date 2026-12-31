module

public import HMY.TrioMass

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


namespace Twin
variable {C : Board X X} {s i j k l m u v w x y z a b d e : X}
variable {F H D E : Wt X}
namespace Trio
variable (p : Trio q C F H)
include p


variable {S T : Finset X}

omit p in
lemma layer_sum (d : Layer C D) (hs : ∀ i ∈ S, ∀ j, 0 < D i j → j ∈ S) (i : X) :
    ∑ j ∈ S, D i j = if i ∈ S then 2 else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,← d.total i]
    refine sum_subset (subset_univ _) (fun j _ hj => ?_)
    have := d.nn i j
    by_contra he
    exact hj (hs i hi j (by omega))
  rw [ite_eq_right hi]
  apply sum_eq_zero
  intro j hj
  have := d.nn i j
  by_contra he
  exact hi (hs j hj i (d.symp (by omega)))

lemma maximum_closed (d : Layer C D) (hs : ∀ i ∈ S, ∀ j, 0 < D i j → j ∈ S)
    (hi : ∀ x, #(S ∩ C x) ≤ #(S ∩ C i)) (hj : 0 < D i j) :
    #(S ∩ C j) = #(S ∩ C i) := by
  obtain ⟨a,ha⟩ := d.row hj
  have h := sum_congr (s₁:=S) rfl (fun x _ => d.cross x i)
  rw [sum_comm (s:=S) (t:=C i) (f:=fun x t => D x t)] at h
  simp_rw [ha.val] at h
  have ht (x : X) : ∑ t ∈ S, D t x = if x ∈ S then 2 else 0 := by
    simp_rw [d.sym _ x];exact layer_sum d hs x
  simp_rw [ht] at h
  have hh (x : X) : (∑ t ∈ S, if x ∈ C t then (1:ℤ) else 0) = (#(S ∩ C x):ℤ) := by
    rw [inter_comm,card_inter_sum]
    simp only [p.adj (i:=x)]
  rw [sum_add_distrib,hh,hh] at h
  have h₁ : (∑ x ∈ C i, if x ∈ S then (2:ℤ) else 0) = 2*(#(S ∩ C i):ℤ) := by
    rw [card_inter_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> norm_num
  rw [h₁] at h
  have := hi j
  have := hi a
  omega

lemma tiny (hs : #S ≤ 3)
    (hf : ∀ i ∈ S, ∀ j, 0 < F i j → j ∈ S)
    (hg : ∀ i ∈ S, ∀ j, 0 < H i j → j ∈ S)
    (hi : i ∈ S) : same F H i = 2 := by
  apply (p.match_iff _).mpr
  intro j
  by_cases hj : j ∈ S
  · by_cases he : i = j
    · subst j;exact p.diag _
    let T := (S.erase i).erase j
    have hv : j ∈ S.erase i := mem_erase.mpr ⟨Ne.symm he,hj⟩
    have ht : #T ≤ 1 := by
      rw [show T = (S.erase i).erase j from rfl,card_erase_of_mem hv,card_erase_of_mem hi]
      omega
    have h₁ : i ∉ T := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have h₂ : j ∉ T := notMem_erase _ _
    have h₃ : insert i (insert j T) = S := by
      unfold T
      rw [insert_erase hv,insert_erase hi]
    let W := F-H
    have hw (x : X) : W x x = 0 := sub_eq_zero.mpr (p.diag _)
    have sy (x y : X) : W x y = W y x := by
      change F x y - H x y = F y x - H y x
      rw [p.blue.sym,p.red.sym]
    have heq (x : X) : W x i + (W x j + ∑ a ∈ T, W x a) = 0 := by
      have h : (∑ a ∈ S, W x a) = 0 := by
        simp only [W,Pi.sub_apply,sum_sub_distrib,layer_sum p.blue hf,layer_sum p.red hg,sub_self]
      rw [← h₃,sum_insert (by simp [he,h₁]),sum_insert h₂] at h
      exact h
    have h₄ (x : X) (hx : x ∈ T) : W x i + W x j = 0 := by
      have h := heq x
      rw [sum_eq_zero (fun a ha => by rw [card_le_one.mp ht a ha x hx,hw])] at h
      omega
    have h₅ := sum_eq_zero h₄
    rw [sum_add_distrib] at h₅
    simp_rw [sy _ i,sy _ j] at h₅
    have h₆ := heq i
    have h₇ := heq j
    rw [hw] at h₆
    rw [sy j i,hw] at h₇
    exact sub_eq_zero.mp (show W i j=0 by omega)
  · have := p.blue.nn i j
    have := p.red.nn i j
    have : ¬ 0 < F i j := fun h => hj (hf i hi j h)
    have : ¬ 0 < H i j := fun h => hj (hg i hi j h)
    omega

end Trio
end Twin

end
end HMY
