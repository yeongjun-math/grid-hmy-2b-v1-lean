module

public import HMY.CandOpposite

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

def soft (q : ℤ) (A : Board X X) := univ.filter fun i => f q A i = 0 ∧ errors A i < 2
def smooth (q : ℤ) (A : Board X X) := univ.filter fun i =>
  f q A i = 0 ∧ errors A i ≤ 2 ∧ (#(miss A i):ℤ) ≤ 2

def trim (A : Board X X) : Wt X := fun i j => if errors A i ≤ 2 then R A i j else 0
def dropped (q : ℤ) (A : Board X X) (i : X) := 2 - ∑ y ∈ smooth q A, trim A i y

lemma slots_nn (A : Board X X) (i : X) : 0 ≤ slots A i := le_max_right _ _
lemma slots_le (A : Board X X) (i : X) : slots A i ≤ 2 := by
  unfold slots; have := er_nn A i; omega

lemma trim_nn (A : Board X X) : nn (trim A) := by
  intro i j; unfold trim; split; exact R_nn _ _ _; exact le_rfl

lemma trim_le (A : Board X X) (i j : X) : trim A i j ≤ R A i j := by
  unfold trim; split; exact le_rfl; exact R_nn _ _ _

lemma trim_cap (A : Board X X) (i : X) : ∑ j, trim A i j ≤ 2 := by
  by_cases h : errors A i ≤ 2
  · simp only [trim,ite_eq_left h]; exact h
  simp [trim,h]

namespace Candidate
variable (p : Candidate q A)
include p

lemma soft_count : (#(soft q A):ℤ) ≤ short A := by
  have hh := cost_of_set (s:=soft q A) (a:=1) (slots_nn A)
    (by
      intro i hi
      have := (mem_filter.mp hi).2.2
      unfold slots
      omega)
  simpa [short] using hh

lemma soft_mass :
    short A - 2*(#(defects q A):ℤ) ≤ ∑ i ∈ soft q A, (2-errors A i) := by
  have h : ∑ i ∈ soft q A, (2-errors A i) =
      ∑ i ∈ (defects q A)ᶜ, slots A i := by
    have hs : soft q A ⊆ (defects q A)ᶜ := by
      intro i hi
      simp [defects,(mem_filter.mp hi).2.1]
    have hh : ∑ i ∈ soft q A, (2-errors A i) = ∑ i ∈ soft q A, slots A i := by
      apply sum_congr rfl
      intro i hi
      have := (mem_filter.mp hi).2.2
      unfold slots; omega
    rw [hh]
    apply sum_subset hs
    intro i hi hn
    have hf : f q A i = 0 := by simpa [defects] using hi
    have he : 2 ≤ errors A i := le_of_not_gt fun h =>
      hn (mem_filter.mpr ⟨mem_univ _,hf,h⟩)
    unfold slots
    omega
  have hh := sum_add_sum_compl (defects q A) (slots A)
  have ht := isum_hi (s:=defects q A) (fun i _ => slots_le A i)
  rw [h]
  unfold short
  omega

lemma wild_size : (#((smooth q A)ᶜ):ℤ) ≤ 10^10*short A := by
  let g := fun i => |(#(miss A i):ℤ) - errors A i|
  let l := fun i => max (errors A i-2) 0
  have h := cost_of_set (s := (smooth q A)ᶜ) (a := 1)
    (w := fun i => gap q A i + g i + l i)
    (fun i => add_nonneg (add_nonneg (gap_nn _ _ _) (abs_nonneg _)) (le_max_right _ _))
    (by
      intro i hi
      have he : ¬ (f q A i = 0 ∧ errors A i ≤ 2 ∧ (#(miss A i):ℤ) ≤ 2) :=
        fun hh => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
      unfold g l gap
      simp only [abs_eq_max_neg]
      omega)
  rw [sum_add_distrib,sum_add_distrib,← gaps] at h
  unfold l g at h
  have := p.total_D
  have := p.defect_distance
  have := p.gap_total
  have := p.pos
  omega

lemma missing (x : X) : 0 ≤ dropped q A x ∧ dropped q A x ≤ 2 := by
  have hg := weight_total (trim_nn A x) (smooth q A)
  have hh := trim_cap A x
  have := sum_nonneg (s := smooth q A) (fun y _ => trim_nn A x y)
  unfold dropped
  omega

lemma drop_bound : ∑ x, dropped q A x ≤ 10^11*short A := by
  have h (x : X) : dropped q A x ≤ slots A x +
      (∑ y ∈ (smooth q A)ᶜ, R A x y) + 2*max (errors A x - 2) 0 := by
    by_cases e : errors A x ≤ 2
    · have ht := sum_add_sum_compl (smooth q A) (R A x)
      rw [← errors] at ht
      unfold dropped slots
      simp only [trim,e,ite_true]
      omega
    have := (p.missing x).2
    have := slots_nn A x
    have := sum_nonneg (s:=(smooth q A)ᶜ) fun y _ => R_nn A x y
    omega
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← short] at hh
  have he : ∑ x, ∑ y ∈ (smooth q A)ᶜ, R A x y =
      ∑ y ∈ (smooth q A)ᶜ, errors A y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => flip_R A x y
  rw [he] at hh
  have := p.wild_size
  have := p.exception_weight (smooth q A)ᶜ
  have := p.total_D
  have := p.pos
  omega


lemma drop_square :
    (∑ i ∈ soft q A, load A (dropped q A) i)^2 ≤ 10^23*(short A)^3 := by
  have h₁ := p.norm (dropped q A)
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    (show (dropped q A i)^2 ≤ 2*dropped q A i by
      nlinarith [(p.missing i).1,(p.missing i).2])
  rw [← mul_sum] at h₂
  have h₃ : 0 ≤ ∑ i, dropped q A i := sum_nonneg fun i _ => (p.missing i).1
  have ht : 0 ≤ short A := by have := p.total_D.1; have := p.pos; omega
  have hq := p.pos
  have h₄ := (sq_le_sq₀ h₃ (by positivity)).mpr p.drop_bound
  have he : ∑ i, (load A (dropped q A) i)^2 ≤ 10^23*(short A)^2 := by
    have h₅ := mul_le_mul_of_nonneg_left h₂ hq.le
    have h₆ := mul_le_mul_of_nonneg_left p.drop_bound hq.le
    have h₇ := mul_le_mul_of_nonneg_right (show q ≤ short A by have := p.total_D.1; omega) ht
    linarith only [h₁,h₄,h₅,h₆,h₇,sq_nonneg (short A)]
  have hh := mul_le_mul p.soft_count he
    (sum_nonneg (fun i _ => sq_nonneg (load A (dropped q A) i))) ht
  apply le_trans (cs_on _ _)
  linarith only [hh]

lemma drop_small (hd : 10^200 * short A ≤ q^2) :
    10^70*(∑ i ∈ soft q A, load A (dropped q A) i) ≤ q*short A := by
  have hq := p.pos
  have ht : 0 ≤ short A := by have := p.total_D.1; omega
  apply cs_root (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left p.drop_square (show (0:ℤ) ≤ 10^140 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg (short A))
  linarith only [h₁,h₂,show 0 ≤ (short A)^3 by positivity]

end Candidate

end Full

end
end HMY
