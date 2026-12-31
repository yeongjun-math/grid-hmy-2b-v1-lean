module

public import HMY.CandSparse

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

namespace Candidate
variable (p : Candidate q A)
include p

lemma signal (hd : Side A D) (hj : f q A j = 0) (he : 0 < D i j)
    (ht : ∀ x ∈ T, x ∈ A i → ∀ y ∈ A j, y ∉ S → 0 < D x y → x=j ∨ 0 < R A j x) :
    touch A T i ≤ touch A (defects q A) i + shadow A S i j +
      pressure A i + 3*pressure A j + 1 := by
  have hh (x : X) (hx : x ∈ A i) : ind T x ≤ ind (defects q A) x +
      (∑ y ∈ A j ∩ S, tag A (x,y)) + left A (other A D) x j + R A j x +
        ind {j} x := by
    have h₁ := left_nn hd.alt.nnD A x j
    have h₂ := R_nn A j x
    have h₃ := ind_nn ({j}:Finset X) x
    have h₄ := ind_nn (defects q A) x
    have h₅ := ind_le T x
    have h₆ : 0 ≤ ∑ y ∈ A j ∩ S, tag A (x,y) := sum_nonneg fun _ _ => tag_nn _ _
    by_cases h : x ∈ T
    · by_cases h' : f q A x = 0
      · by_cases h'' : x=j
        · have : ind ({j}:Finset X) x = 1 := by simp [ind,h'']
          omega
        by_cases h''' : 0 < R A j x
        · omega
        have hu : left A D j x ≤ ∑ y ∈ A j ∩ S, tag A (x,y) := by
          rw [left_sym hd.symD,← sum_cut _ S]
          have hz : ∑ y ∈ A j \ S, D x y = 0 := by
            apply sum_eq_zero
            intro y hy
            obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
            have : ¬0 < D x y := fun hD =>
              (ht x h hx y ha hb hD).elim h'' h'''
            have := hd.nnD x y
            omega
          rw [hz,zero_add]
          exact sum_le_sum fun y _ => hd.tag_le x y
        have hh := p.transmit hd h' hj hx
        omega
      have : ind (defects q A) x = 1 := by simp [ind,defects,h']
      omega
    have : ind T x = 0 := by simp [ind,h]
    omega
  have hb := sum_le_sum hh
  rw [← load,load_ind,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← load,load_ind,← shadow] at hb
  have h₁ := (weight_total (R_nn A j) (A i)).trans
    (Side.row_bound (Or.inl rfl : Side A (R A)) j)
  have h₂ := weight_total (ind_nn ({j}:Finset X)) (A i)
  rw [sum_ind,card_singleton,Nat.cast_one] at h₂
  unfold touch at *
  linarith only [hb,p.cancel_count hd he,h₁,h₂]

lemma avoid_cover (hd : Side A D) {w : ℤ} (hw : 1 ≤ w)
    (hs : 10^10*w^2*(#S:ℤ) ≤ q^2) (hq : 100*w ≤ q)
    (ht : q^2 ≤ w*(#T:ℤ)) :
    ∃ B : Finset X, (#B:ℤ) ≤ 10^11*w^2*q ∧
      ∀ i ∉ B, ∀ j ∉ B, 0 < D i j →
      ∃ x ∈ T, x ∈ A i ∧ ∃ y ∈ A j, y ∉ S ∧ 0 < D x y ∧ x ≠ j ∧ R A j x = 0 := by
  obtain ⟨B₁,hB₁,h₁⟩ := p.rare_neighbors _ hw ht
  have hw' : 1 ≤ 100*w := by omega
  obtain ⟨B₂,hB₂,h₂⟩ := p.pressure_screen hw'
  obtain ⟨B₃,hB₃,h₃⟩ := p.few_defect_neighbors hw'
  have hs' : 10^6*(100*w)^2*(#S:ℤ) ≤ q^2 := by linarith only [hs]
  obtain ⟨B₄,hB₄,h₄⟩ := p.shadow_cover hw' hs'
  let K := B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ defects q A
  refine ⟨K,?_,?_⟩
  · have h₁' := card_union_le B₁ B₂
    have h₂' := card_union_le (B₁ ∪ B₂) B₃
    have h₃' := card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
    have h₄' := card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄) (defects q A)
    have he : w*q ≤ w^2*q := by
      linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ w*q by have := p.pos; positivity)]
    unfold K
    linarith only [h₁',h₂',h₃',h₄',p.gap_places,hB₁,hB₂,hB₃,hB₄,he,
      mul_le_mul_of_nonneg_right hw p.pos.le,p.pos]
  intro i hi j hj he
  simp only [K,defects,mem_union,mem_filter,mem_univ,true_and,not_or,ne_eq,not_not] at hi hj
  by_contra! hn
  have hh := p.signal (S:=S) (T:=T) hd hj.2 he (by
    intro x hx ha y hy hb ht
    by_cases e : x=j
    · exact Or.inl e
    have := hn x hx ha y hy hb ht e
    have := R_nn A j x
    right; omega)
  have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ w by omega)
  linarith only [ha,hq,h₁ i hi.1.1.1.1,h₂ i hi.1.1.1.2,h₂ j hj.1.1.1.2,
    h₃ i hi.1.1.2,h₄ i hi.1.2 j hj.1.2,p.pos]

end Candidate

end Full

end
end HMY
