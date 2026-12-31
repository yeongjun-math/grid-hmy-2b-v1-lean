module

public import HMY.FewFill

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

namespace Few
variable (p : Few q e A)
include p


lemma repeat_count : (#(repeated (patched q A)):ℤ) ≤ (#(repeated A):ℤ) + 12000*e := by
  let C := patched q A
  have h (i : X) : ind (repeated C) i ≤ ind (repeated A) i + (errors C i - errors A i) := by
    have he : errors A i ≤ errors C i := p.mono i
    by_cases hm : errors A i = errors C i
    · have hh : ∀ j, R A i j = R C i j := by
        intro j
        exact (sum_eq_sum_iff_of_le (s:=univ) (f:=R A i) (g:=R C i)
          (fun k _ => p.R_mono i k)).mp hm j (mem_univ _)
      simp [ind,repeated,hh,hm]
    have := ind_nn (repeated A) i
    have := ind_le (repeated C) i
    omega
  have ht := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_ind,sum_ind] at ht
  exact ht.trans (add_le_add_right p.added _)

lemma new_surplus :
    ∑ i, max (errors (patched q A) i-2) 0 ≤ 12001*e := by
  have h (i : X) : max (errors (patched q A) i-2) 0 ≤
      over2 A i + (errors (patched q A) i - errors A i) := by
    have := p.mono i; unfold over2; omega
  have ht := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib] at ht
  linarith only [ht,p.surplus,p.added]

lemma end_bounds (hd : short A ≤ 4*q+e) :
    (#(repeated A):ℤ) + 4*q-e ≤ ∑ i, (2 - errors A i) ∧
    ∑ i, (2 - errors A i) ≤ 4*q+e := by
  have hl := repeats_total p.plain
  have hr := p.tolerance
  have ht := total_def A
  rw [p.order] at ht
  have h := total_slots A
  rw [← short] at h
  have hu : 0 ≤ ∑ i, max (errors A i-2) 0 := sum_nonneg fun _ _ => le_max_right _ _
  constructor
  · linarith only [ht,hl,hr,p.base]
  · omega

lemma near (hd : short A ≤ 4*q+e) : Near q (12001*e) (patched q A) := by
  have he := p.base
  have hs := p.small
  refine ⟨p.reg.max_bound (by omega) (by omega) p.new_surplus,by omega,
    by nlinarith [p.root],by omega,p.new_surplus,?_⟩
  rw [abs_le]
  have ha := p.added
  have hh := p.end_bounds hd
  have h := sum_le_sum (s:=univ) (fun i _ => p.mono i)
  rw [sum_sub_distrib] at ha
  simp only [sum_sub_distrib] at hh ⊢
  omega

theorem impossible (hd : short A ≤ 4*q+e) : False := by
  have := p.end_bounds hd
  have := p.repeat_count
  have := p.small
  have := p.base
  exact (p.near hd).impossible_three p.even p.thin_loops (by omega)

end Few
end Full

end
end HMY
