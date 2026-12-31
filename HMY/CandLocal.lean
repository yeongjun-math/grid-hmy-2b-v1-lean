module

public import HMY.CandDichotomy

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

lemma over_nn (a : ℤ) : 0 ≤ a^2-a := by
  have := pairs_nn a; unfold pairs at this; linarith

namespace Candidate
variable (p : Candidate q A)
include p

lemma neighbor_pairs (hi : T ⊆ A i) :
    ∑ x ∈ univ \ {i}, pairs (touch A T x) = ∑ a ∈ T, ∑ b ∈ T, R A a b := by
  rw [restrict_pairs p.plain]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases he : a=b
  · subst b; simp
  rw [ite_eq_right he,sub_zero]
  have ha' := p.swap (hi ha)
  have hb' := p.swap (hi hb)
  have h : (A a ∩ A b) ∩ (univ \ {i}) = (A a ∩ A b).erase i := by
    ext; simp; tauto
  rw [h,card_erase_of_mem (mem_inter.mpr ⟨ha',hb'⟩)]
  have ht := meet_signed A a b
  rw [ite_eq_right he,ite_eq_right (not_missed ha' hb')] at ht
  have := R_nn A a b
  omega

lemma slim_pairs (h : Slim (R A) L) (hi : T ⊆ A i) (hl : T ⊆ L) :
    ∑ x ∈ univ \ {i}, pairs (touch A T x) ≤ (#T:ℤ) := by
  rw [p.neighbor_pairs hi]
  simpa using isum_hi (fun a ha => (h.mono (R_nn A) hl) a ha)

lemma local_cap (h : Slim (R A) L) (hi : T ⊆ A i) (hl : T ⊆ L)
    (hs : S ⊆ univ \ {i}) :
    2*(∑ x ∈ S, touch A T x) ≤ 2*(#S:ℤ) + #T := by
  have hh (x : X) (_ : x ∈ S) : 2*touch A T x ≤ 2 + pairs (touch A T x) := by
    have he := pairs_nn (touch A T x-1)
    unfold pairs at *
    linarith
  have he := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  linarith only [he,(weight_mono (fun x => pairs_nn (touch A T x)) hs).trans
    (p.slim_pairs h hi hl)]

lemma common_cap (h : Slim (R A) L) (hi : i ≠ j) :
    (#((A i ∩ A j) ∩ L):ℤ) ≤ 2 := by
  let T := (A i ∩ A j) ∩ L
  have h₁ : T ⊆ A i := inter_subset_left.trans inter_subset_left
  have h₂ : T ⊆ A j := inter_subset_left.trans inter_subset_right
  have h₃ := p.slim_pairs h h₁ inter_subset_right
  have hh := (single_le_sum (f:=fun x => pairs (touch A T x))
    (fun x _ => pairs_nn _) (show j ∈ univ \ {i} by simp [Ne.symm hi])).trans h₃
  rw [touch,inter_eq_right.mpr h₂,pairs] at hh
  change (#T:ℤ) ≤ 2
  by_contra! hn
  nlinarith only [hh,hn]

lemma outer_cap (h : Slim (R A) L) (hf : ∀ x ∈ L, f q A x = 0) (i : X) :
    touch A L i ≤ q+1 := by
  let T := A i ∩ L
  have h₁ : T ⊆ A i := inter_subset_left
  have h₂ : T ⊆ L := inter_subset_right
  have he := p.local_cap h h₁ h₂ (Subset.refl _)
  rw [restrict_linear p.plain] at he
  have hh (x : X) (hx : x ∈ T) : (#(A x ∩ (univ \ {i})):ℤ) = q := by
    have hu : A x ∩ (univ \ {i}) = (A x).erase i := by ext; simp; tauto
    rw [hu,card_erase_of_mem (p.swap (h₁ hx))]
    have := hf x (h₂ hx)
    unfold f at this
    have := p.pos
    omega
  have hn : (#((univ:Finset X) \ {i}):ℤ) = q^2+q := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
    have hsz := p.order
    have := sq_nonneg q
    have := p.pos
    omega
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,hn] at he
  change (#T:ℤ) ≤ q+1
  by_contra! hx
  have hl : q+2 ≤ (#T:ℤ) := by omega
  linarith only [he,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*q-1 by have := p.pos; omega),
    p.large]

lemma adj_repeat (h : Slim (R A) L) (i : X) :
    4*(∑ x ∈ A i ∩ L, R A i x) ≤ 3*(#(A i):ℤ) +
      2*∑ x, ((R A i x)^2 - R A i x) := by
  have hs : A i ⊆ univ \ {i} := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ _,fun he => p.plain.diag i (mem_singleton.mp he ▸ hx)⟩
  have he := p.local_cap h (T:= A i ∩ L) inter_subset_left inter_subset_right hs
  rw [restrict_linear p.plain] at he
  have ht (x : X) (_ : x ∈ A i ∩ L) : 2*R A i x ≤ (#(A x ∩ A i):ℤ) +
      ((R A i x)^2-R A i x) := by
    by_cases hr : 0 < R A i x
    · rw [inter_comm,R_eq hr]
      nlinarith [sq_nonneg (R A i x-1)]
    rw [show R A i x = 0 by have := R_nn A i x; omega]; simp
  have hh := sum_le_sum ht
  rw [← mul_sum,sum_add_distrib] at hh
  have hu := weight_total (fun x => over_nn (R A i x)) (A i ∩ L)
  have hp : (#(A i ∩ L):ℤ) ≤ #(A i) := Int.ofNat_le.mpr (card_le_card inter_subset_left)
  linarith only [he,hh,hu,hp]

end Candidate

end Full

end
end HMY
