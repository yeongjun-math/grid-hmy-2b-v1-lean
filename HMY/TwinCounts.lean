module

public import HMY.TwinBase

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
def active (F H : Wt X) := univ.filter fun i => 0 < same F H i
def single (F H : Wt X) := univ.filter fun i => same F H i = 1

namespace Duo
variable (p : Duo q C s F H)
include p

lemma adj : i ∈ C j ↔ j ∈ C i := symm_mem p.sym
lemma symm (h : i ∈ C j) : j ∈ C i := p.adj.mp h

lemma self : s ∈ C s := (p.lone _).mpr rfl

lemma co (i j : X) : (#(C i ∩ C j) : ℤ) =
    (if j = i then q else 0) + 1 + H i j - F i j := by
  by_cases e : i = j
  · subst j
    rw [inter_self,p.deg,p.diag]
    simp
  rw [p.code i j e,ite_eq_right (Ne.symm e),zero_add]

lemma code_le (h : i ≠ j) : (#(C i ∩ C j) : ℤ) ≤ 3 := by
  rw [p.code _ _ h]
  have := p.blue.nn i j
  have := p.red.upper i j
  omega

lemma code_min (i j : X) : F i j ≤ H i j + 1 := by
  by_cases e : i = j
  · subst j
    rw [p.diag]
    omega
  have := p.code _ _ e
  omega

lemma witness (h : i ≠ j) (he : F i j = H i j) :
    ∃ x, x ∈ C i ∧ x ∈ C j ∧ ∀ y, y ∈ C i → y ∈ C j → y=x := by
  have hc : #(C i ∩ C j) = 1 := by have := p.code _ _ h; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have hr := mem_inter.mp (show x ∈ C i ∩ C j by rw [hx]; simp)
  refine ⟨x,hr.1,hr.2,fun y hi hj => ?_⟩
  have hy := mem_inter.mpr ⟨hi,hj⟩
  rwa [hx,mem_singleton] at hy

lemma exclude (h : H i j < F i j) (h₁ : x ∈ C i) (h₂ : x ∈ C j) : False := by
  have hn : i ≠ j := by
    intro e
    subst j
    rw [p.diag] at h
    omega
  have hp := card_pos.mpr (show (C i ∩ C j).Nonempty from ⟨x,mem_inter.mpr ⟨h₁,h₂⟩⟩)
  have := p.code _ _ hn
  omega

lemma common_sym (i j : X) : cap F H i j = cap F H j i := by
  unfold cap
  rw [p.blue.sym i j,p.red.sym i j]

lemma common_nn (i j : X) : 0 ≤ cap F H i j := le_min (p.blue.nn _ _) (p.red.nn _ _)

lemma common_diag (i : X) : cap F H i i = F i i := by simp [cap,p.diag]

lemma common_le (i j : X) : cap F H i j ≤ same F H i :=
  single_le_sum (f := cap F H i) (fun t _ => p.common_nn i t) (mem_univ j)

lemma low (i : X) : 0 ≤ same F H i := sum_nonneg fun t _ => p.common_nn i t

lemma high (i : X) : same F H i ≤ 2 :=
  (sum_le_sum (s := univ) (f := cap F H i) (g := F i)
    (fun _ _ => min_le_left _ _)).trans_eq (p.blue.total i)

lemma zero (hz : same F H i = 0) (j : X) : cap F H i j = 0 := by
  have := p.common_le i j
  have := p.common_nn i j
  omega

lemma disj (hz : same F H i = 0) (ha : 0 < F i j) (hb : 0 < H i j) : False := by
  have := p.zero hz j
  unfold cap at this
  omega

lemma match_iff (i : X) : same F H i = 2 ↔ ∀ j, F i j = H i j := by
  constructor
  · intro h j
    have hf := (sum_eq_sum_iff_of_le (s := univ) (f := cap F H i) (g := F i)
      (fun _ _ => min_le_left _ _)).mp (h.trans (p.blue.total _).symm) j (mem_univ _)
    have hg := (sum_eq_sum_iff_of_le (s := univ) (f := cap F H i) (g := H i)
      (fun _ _ => min_le_right _ _)).mp (h.trans (p.red.total _).symm) j (mem_univ _)
    exact hf.symm.trans hg
  · intro h
    simpa only [same,cap,h,min_self] using p.red.total i

lemma two_place (h : same F H i = 2) : i ∈ C s := by
  by_contra hn
  have hloop (j : X) (hj : j ∈ C i) : j ∉ C j := by
    intro hc
    have e := (p.lone j).mp hc
    subst j
    exact hn (p.symm hj)
  obtain ⟨m,hm⟩ := degree_even_on p.sym (C i) hloop
  have hval (j : X) (hj : j ∈ C i) : (#(C i ∩ C j):ℤ) = 1 := by
    have hn' : i ≠ j := by
      intro e
      subst j
      exact hloop i hj hj
    rw [p.code i j hn',(p.match_iff _).mp h j]
    omega
  rw [sum_congr rfl hval,sum_const,nsmul_eq_mul,p.deg] at hm
  obtain ⟨a,ha⟩ := p.even
  omega

lemma active_size : 10*(#(active F H):ℤ) ≤ 41*q := by
  have hh := cost_of_set (s := active F H) (a := 1) p.low
    (fun i hi => by have := (mem_filter.mp hi).2; omega)
  have := p.ceil
  omega

lemma single_size : 18*q ≤ 10*(#(single F H):ℤ) := by
  have hh (i : X) : same F H i ≤ (if i ∈ single F H then 1 else 0) +
      (if i ∈ C s then 2 else 0) := by
    have := p.high i
    by_cases ht : same F H i = 2
    · rw [ite_eq_left (p.two_place ht)]
      split <;> omega
    by_cases hs : same F H i = 1
    · rw [ite_eq_left (show i ∈ single F H by simp [single,hs])]
      split <;> omega
    split <;> split <;> omega
  have hu := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,← sum_filter,← sum_filter] at hu
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,p.deg] at hu
  have := p.floor
  have := p.large
  omega

lemma five (S T : Finset X) (ht : 10*(#T:ℤ) ≤ 42*q)
    (h : ∀ i ∈ S, C i ⊆ T) : #S ≤ 4 := by
  by_contra! hn
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (s := S) (n := 5) (by omega)
  have hh := overlap_in (a := q+1) (b := 3) C U T (by norm_num)
    (fun i _ => (p.deg i).ge) (fun i hi => h i (hu hi))
    (fun _ _ _ _ he => p.code_le he)
  rw [hc] at hh
  have := p.large
  norm_num at hh
  omega

end Duo
end Twin

end
end HMY
