module

public import HMY.LiftPatch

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

lemma exact_row (hs : 100*(#S:ℤ) ≤ q) (hm : Sym M)
    (hr : ∀ i, i ∉ S → row M i = 2) (hz : Supported S (rot C M)) (i : X) :
    row M i = 2 := by
  by_cases hi : i ∈ S
  · obtain ⟨g,hg⟩ := p.choose_alone hs
    obtain ⟨ht,hn,hu⟩ := p.lone_mem (hg i)
    have hh := p.rot_row hm (g i)
    have hzero : row (rot C M) (g i) = 0 := sum_eq_zero fun t _ => hz _ _ (Or.inl hn)
    rw [hzero,hr _ hn] at hh
    have he : ∑ t ∈ C (g i), (row M t - 2) = row M i - 2 := by
      apply sum_eq_single_of_mem i ht
      intro t ht he
      rw [hr t (fun h => he (hu t h ht)),sub_self]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,p.deg] at he
    omega
  exact hr _ hi

lemma exact_sign (hs : 100*(#S:ℤ) ≤ q) (hd : nn D) (ht : ∀ i, size D i ≤ 4)
    (hm : Sym M) (hb : ∀ i j, i ∉ S ∨ j ∉ S → M i j = D i j)
    (hr : Supported S (rot C M)) : nn M := by
  intro i j
  by_cases hn : i ∉ S ∨ j ∉ S
  · rw [hb _ _ hn]
    exact hd _ _
  have h₁ := p.touching j (nz D i)
  have h₂ := nz_card D i
  obtain ⟨x,hx,ho⟩ := p.alone_pick hs j
    (T := Lift.touching C j (nz D i)) (by have := ht i; omega)
  obtain ⟨hj,hx',hu⟩ := p.lone_mem hx
  have hh : left C M x i = M i j := by
    rw [left_sym hm]
    apply sum_eq_single_of_mem _ hj
    intro t hxt htj
    rw [hb _ _ (Or.inr (fun h => htj (hu t h hxt)))]
    by_contra ht'
    exact not_touch ho (p.swap hj) (mem_filter.mpr ⟨mem_univ _,ht'⟩) htj (p.swap hxt)
  have h := hr i x (Or.inr hx')
  rw [rot,hh] at h
  rw [← sub_eq_zero.mp h]
  exact sum_nonneg (fun t _ => by rw [hb _ _ (Or.inr hx')]; exact hd _ _)

lemma exact_rot (hs : 100*(#S:ℤ) ≤ q) (hm : Sym M) (hn : nn M)
    (hr : ∀ i, row M i = 2) (hz : Supported S (rot C M)) : rot C M = 0 := by
  have hd (i : X) : size M i ≤ 4 := by rw [hn.size_eq,hr]; norm_num
  funext i j
  obtain ⟨x,hx,ho⟩ := p.alone_pick hs i
    ((p.obstacle_card hd j).trans (by norm_num : 64 ≤ 200))
  obtain ⟨hi,hx',hu⟩ := p.lone_mem hx
  have hh := p.quiet hm ((hr j).trans (hr x).symm) ho
  have h₁ : left C (rot C M) j x = 0 := sum_eq_zero fun t _ => hz _ _ (Or.inr hx')
  have h₂ : left C (rot C M) x j = rot C M i j := by
    apply sum_eq_single_of_mem _ hi
    intro t ht hn
    exact hz _ _ (Or.inl (fun h => hn (hu t h ht)))
  rw [rot,h₁,h₂] at hh
  change rot C M i j = 0
  omega

lemma layer_of (hm : Sym M) (hn : nn M) (hr : ∀ i, row M i = 2) (hc : rot C M = 0) :
    Twin.Layer C M := by
  refine ⟨hn,hm,hr,fun i j => ?_⟩
  have hh : rot C M i j = 0 := by rw [hc]; rfl
  rw [rot,left_sym hm,left_sym hm] at hh
  exact sub_eq_zero.mp hh

lemma finish_one (hs : 100*(#S:ℤ) ≤ q) (hd : nn D) (ht : ∀ i, size D i ≤ 4)
    (hm : Sym M) (hb : ∀ i j, i ∉ S ∨ j ∉ S → M i j = D i j)
    (hr : ∀ i, i ∉ S → row D i = 2) (hz : Supported S (rot C M)) :
    Twin.Layer C M ∧ rot C M = 0 := by
  have he (i : X) (hi : i ∉ S) : row M i = 2 :=
    (sum_congr rfl fun j _ => hb i j (Or.inl hi)).trans (hr i hi)
  have hn := p.exact_sign hs hd ht hm hb hz
  have hrow := p.exact_row hs hm he hz
  have hc := p.exact_rot hs hm hn hrow hz
  exact ⟨p.layer_of hm hn hrow hc,hc⟩

end Tight

end Lift

end
end HMY
