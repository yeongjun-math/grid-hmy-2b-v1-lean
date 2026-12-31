module

public import HMY.TwinCounts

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

def inner (C : Board X X) (F H : Wt X) (i : X) :=
   ∑ x ∈ C i, ∑ y ∈ C i, cap F H x y

def loopF (F : Wt X) := univ.filter fun i => 0 < F i i

namespace Duo
variable (p : Duo q C s F H)
include p

lemma parity (S : Finset X) (h : ∀ x ∈ S, F x x = 0) :
    2 ∣ ∑ x ∈ S, ∑ y ∈ S, cap F H x y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨k,hk⟩ := ih fun x hx => h x (mem_insert_of_mem hx)
    refine ⟨k + ∑ y ∈ S, cap F H i y,?_⟩
    rw [sum_insert hi,sum_insert hi,p.common_diag,h i (mem_insert_self _ _)]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib,hk]
    simp_rw [p.common_sym _ i]
    ring

lemma in_nbr (hi : i ∈ C x) (hj : j ∈ C x) : cap F H i j = F i j := by
  apply min_eq_left
  exact le_of_not_gt (fun e => p.exclude e (p.symm hi) (p.symm hj))

lemma quad (r : Row F i a b) : inner C F H i =
    (#(C i ∩ C a) : ℤ) + #(C i ∩ C b) := by
  have h (x : X) (hx : x ∈ C i) :
      ∑ y ∈ C i, cap F H x y = (if x ∈ C a then (1:ℤ) else 0) +
          (if x ∈ C b then 1 else 0) := by
    rw [sum_congr rfl (fun y hy => p.in_nbr hx hy),p.blue.cross,r.val]
    simp only [p.adj (i:=a) (j:=x),p.adj (i:=b) (j:=x)]
  rw [inner,sum_congr rfl h,sum_add_distrib,← card_inter_sum,← card_inter_sum,
    inter_comm _ (C i),inter_comm (C b) (C i)]

lemma diag_le (hx : x ∈ C i) : F x x ≤ inner C F H i := by
  rw [← p.common_diag]
  exact (single_le_sum (f := cap F H x) (fun j _ => p.common_nn x j) hx).trans
    (single_le_sum (f := fun j => ∑ y ∈ C i, cap F H j y)
      (fun j _ => sum_nonneg fun y _ => p.common_nn j y) hx)

lemma inner_zero (hz : same F H i = 0) : inner C F H i = 0 := by
  have h (a : X) (ha : 0 < F i a) : (#(C i ∩ C a):ℤ) = 0 := by
    have hh := p.zero hz a
    unfold cap at hh
    have hn : i ≠ a := by
      intro e
      subst a
      rw [p.diag] at hh
      have := p.diag i
      omega
    have := p.code _ _ hn
    omega
  obtain ⟨a,b,r⟩ := p.blue.splitRow i
  rw [p.quad r,h a r.pos,h b r.flip.pos,add_zero]

lemma single_cap (hi : same F H i = 1) : ∃ a, ∀ j, cap F H i j = dotAt a j :=
  unit_sum (p.common_nn i) hi

lemma inner_one (hi : same F H i = 1) (ha : 0 < cap F H i a) :
    inner C F H i = (#(C i ∩ C a):ℤ) := by
  have hc : ∀ j, cap F H i j = dotAt a j := by
    obtain ⟨b,hb⟩ := p.single_cap hi
    have he : a = b := by
      by_contra hn
      simp [hb,dotAt,hn] at ha
    rwa [he]
  unfold cap at ha
  obtain ⟨b,r⟩ := p.blue.row (show 0 < F i a by omega)
  rw [p.quad r]
  have hh := hc b
  unfold cap dotAt at hh
  have hne : i ≠ b := by
    intro e
    subst b
    have := p.diag i
    by_cases he : i = a
    · subst a
      have := r.two
      simp at hh
      omega
    rw [ite_eq_right he] at hh
    have := r.flip.pos
    omega
  have ht := p.code i b hne
  by_cases he : b = a
  · subst b
    have := r.two
    simp at hh
    omega
  rw [ite_eq_right he] at hh
  have := r.flip.pos
  omega

lemma inner_two (hi : same F H i = 2) :
    inner C F H i = q * F i i + 2 := by
  obtain ⟨a,b,r⟩ := p.blue.splitRow i
  have hh := (p.match_iff _).mp hi
  rw [p.quad r,p.co,p.co,hh a,hh b,r i]
  simp only [dotAt, eq_comm (a := i)]
  split <;> split <;> ring

lemma diag_free (hi : F i i = 0) : inner C F H i ≤ 2 := by
  have := p.low i
  have := p.high i
  rcases (show same F H i = 0 ∨ same F H i = 1 ∨ same F H i = 2 by omega) with h|h|h
  · rw [p.inner_zero h]; omega
  · obtain ⟨a,ha⟩ := p.single_cap h
    have hp : cap F H i a = 1 := by simp [ha,dotAt]
    have hn : i ≠ a := by
      intro e
      subst a
      rw [p.common_diag,hi] at hp
      omega
    rw [p.inner_one h (show 0 < cap F H i a by omega),p.code i a hn]
    have := p.red.upper i a
    unfold cap at hp
    omega
  · rw [p.inner_two h,hi,mul_zero]; omega

lemma double_edge (hi : same F H i = 1) (hn : ∀ x ∈ C i, F x x = 0) :
    ∃ a, (F i a = 2 ∧ H i a = 1) ∨ (H i a = 2 ∧ F i a = 1) := by
  obtain ⟨a,ha⟩ := p.single_cap hi
  have hp : cap F H i a = 1 := by simp [ha,dotAt]
  have he : 2 ∣ inner C F H i := p.parity (C i) hn
  rw [p.inner_one hi (show 0 < cap F H i a by omega),p.co] at he
  have := p.blue.upper i a
  have := p.red.upper i a
  obtain ⟨u,hu⟩ := p.even
  refine ⟨a,?_⟩
  unfold cap at hp
  split at he <;> omega

lemma loops_le : #(loopF F) ≤ 4 := by
  apply p.five _ (active F H) (by have := p.active_size; have := p.large; omega)
  intro i hi x hx
  have h := (mem_filter.mp hi).2
  have := p.diag_le (p.symm hx)
  have := p.low x
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra! he
  have := p.inner_zero (show same F H x = 0 by omega)
  omega

end Duo
end Twin

end
end HMY
