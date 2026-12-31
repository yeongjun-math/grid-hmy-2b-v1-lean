module

public import HMY.CandSend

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
variable {d e r n b₀ a₀ c₀ : ℤ} {Z I K S₀ T₀ L₀ W₁ : Finset X}
set_option exponentiation.threshold 10000

namespace Holes
variable (p : Holes q A S)
include p

lemma sent_R (hi : strong q A S i) (hj : strong q A S j) (he : 0 < R A i j) :
    1 = R A i j ∧ touch A (clean A S) i ≤
      (∑ x ∈ A i ∩ clean A S, line A j (mate A x)) + pressure A i + 2*pressure A j := by
  have hh := p.through_clean (Or.inl rfl) hj he
  change _ ≤ (∑ x ∈ A i ∩ clean A S, line A j (mate A x)) + _ + _ at hh
  constructor
  · by_contra hn
    have ht := mul_le_mul_of_nonneg_left (show 2 ≤ R A i j by omega)
      (touch_nn A (clean A S) i)
    have hu := isum_hi (s:=A i ∩ clean A S) (w:=fun x => line A j (mate A x))
      (a:=1) (fun _ _ => ind_le _ _)
    change _ ≤ touch A (clean A S) i * 1 at hu
    linarith only [hh,ht,hu,hi.2.1,hj.2.1,p.strong_many hi,p.pos]
  linarith only [hh,mul_le_mul_of_nonneg_left (show 1 ≤ R A i j from he)
    (touch_nn A (clean A S) i)]

lemma mate_intersection (hj : j ≠ l) (i : X) :
    (∑ x ∈ A i ∩ clean A S, line A j (mate A x)) +
      (∑ x ∈ A i ∩ clean A S, line A l (mate A x)) ≤ touch A (clean A S) i + 2 := by
  let T := (A i ∩ clean A S).image (mate A)
  have ht : Set.InjOn (mate A) ↑(A i ∩ clean A S) :=
    (clean_inj A S).mono (show (↑(A i ∩ clean A S):Set X) ⊆ ↑(clean A S)
      from fun _ hx => (mem_inter.mp hx).2)
  have hs : T ⊆ univ \ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact clean_out (clean_pair (mem_inter.mp hx).2)
  have h₁ := two_in (show A j ∩ T ⊆ T from inter_subset_right)
    (show A l ∩ T ⊆ T from inter_subset_right)
  have h₂ : A j ∩ T ∩ (A l ∩ T) ⊆ (A j ∩ A l) ∩ (univ \ S) := by
    intro x hx
    simp only [mem_inter] at hx
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1.1,hx.2.1⟩,hs hx.1.2⟩
  have h₃ := (Int.ofNat_le.mpr (card_le_card h₂)).trans (p.partial_code hj)
  have h₄ : (#T:ℤ) = touch A (clean A S) i := by unfold T touch; rw [card_image_of_injOn ht]
  have he (v : X) : ∑ x ∈ A i ∩ clean A S, line A v (mate A x) = (#(A v ∩ T):ℤ) := by
    rw [← sum_image ht,← stripe, stripe_line]; rfl
  rw [he,he]; omega

lemma strong_domain (ht : ∀ i ∉ T, strong q A S i) : Holes q A T := by
  refine ⟨⟨p.toCandidate,?_,?_⟩,?_⟩
  · intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (ht i hn).1
  · apply slim_of (R_nn A)
    intro i hi j hj l hl he hf hn
    have h₁ := ht i (mem_sdiff.mp hi).2
    have h₂ := ht j (mem_sdiff.mp hj).2
    have h₃ := ht l (mem_sdiff.mp hl).2
    obtain ⟨ha,hb⟩ := p.sent_R h₁ h₂ he
    have hne : j ≠ l := by intro h; have := hn h; omega
    linarith only [hb,(p.sent_R h₁ h₃ hf).2,p.mate_intersection hne i,p.strong_many h₁,
      h₁.2.1,h₂.2.1,h₃.2.1,p.large]
  intro i hi j hj
  exact p.no_strong_hole (ht i (mem_sdiff.mp hi).2) (ht j (mem_sdiff.mp hj).2)

end Holes

end Full

end
end HMY
