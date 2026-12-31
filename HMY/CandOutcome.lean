module

public import HMY.CandSizes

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

lemma three_scales (hr : 10^6 ≤ r) :
    ∃ u : ℤ, 1 ≤ u ∧ ∃ m : ℤ, ∀ q : ℤ, m ≤ q →
      ∃ d e b₀, Jump q r d e ∧ Jump q r e b₀ ∧ q ≤ u*d := by
  obtain ⟨v,hv,mv,h₁⟩ := first_scale hr (w:=1) le_rfl
  obtain ⟨w,hw,mw,h₂⟩ := first_scale hr hv
  obtain ⟨u,hu,mu,h₃⟩ := first_scale hr hw
  refine ⟨u,hu,max mv (max mw mu),?_⟩
  intro q hq
  obtain ⟨b,hb,hv',_⟩ := h₁ q (by omega)
  obtain ⟨e,he,hw',he'⟩ := h₂ q (by omega)
  obtain ⟨d,hd,hu',hd'⟩ := h₃ q (by omega)
  exact ⟨d,e,b,next_scale hd he hw' hd',next_scale he hb hv' he',hu'⟩

namespace Candidate
variable (p : Candidate q A)
include p

lemma only_repeat (hq : 10^1500 ≤ q) (hr : 10^1364 ≤ r) :
    Covered (R A) (r*q) ∨ ∃ S, Holes q A S ∧ (#S:ℤ) ≤ r*q := by
  have h := mul_le_mul_of_nonneg_right hr p.pos.le
  rcases p.either_cover hq with ⟨S,hs,hS⟩|⟨T,ht,hT⟩
  · exact Or.inl ⟨S,by linarith only [hs,h,p.pos],hS⟩
  obtain ⟨S,hs,hf,hsR,_⟩ := p.both_sparse (by omega)
  have hn : univ \ (S ∪ T) ⊆ univ \ S := sdiff_subset_sdiff (Subset.refl _) subset_union_left
  have ho (i : X) (hi : i ∈ univ \ (S ∪ T)) : i ∉ T :=
    fun ht => (mem_sdiff.mp hi).2 (mem_union_right _ ht)
  refine Or.inr ⟨S ∪ T,⟨⟨p,hf.trans subset_union_left,hsR.mono (R_nn A) hn⟩,
    fun i hi j hj => hT i (ho i hi) j (ho j hj)⟩,?_⟩
  have he : (#(S ∪ T):ℤ) ≤ (#S:ℤ)+#T := by exact_mod_cast card_union_le S T
  linarith only [h,hs,ht,he,p.pos]

lemma cover {u : ℤ} (hu : 1 ≤ u) (hq : 10^1500 ≤ q) (hr : 10^1364 ≤ r)
    (h₁ : Jump q r d e) (h₂ : Jump q r e b₀) (hw : q ≤ u*d)
    (hs : 10^10*(2*u)^2*r ≤ q) (ht : 10^12*(2*u)^3 ≤ q) :
    Covered (R A) ((r+10^11*(2*u)^2)*q) := by
  have hi : 0 ≤ 10^11*(2*u)^2*q := by have := p.pos; positivity
  rcases p.only_repeat hq hr with ⟨S,hS,hc⟩|⟨S,h,hS⟩
  · exact ⟨S,by linarith only [hS,hi],hc⟩
  have hd : 10^10*(2*u)^2*(#S:ℤ) ≤ q^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs p.pos.le,
      mul_le_mul_of_nonneg_left hS (show 0 ≤ 10^10*(2*u)^2 by positivity)]
  rcases p.dichotomy (Or.inl rfl) h.thin (by omega : 1 ≤ 2*u) hd ht with ⟨T,hT,hc⟩|hT
  · exact ⟨T,by linarith only [hT,hS],hc⟩
  have hh : (#((univ \ S) \ far A (R A) (univ \ S)):ℤ) ≤ d*q := by
    apply (mul_le_mul_iff_right₀ (show 0 < u by omega)).mp
    linarith only [hT,mul_le_mul_of_nonneg_right hw p.pos.le]
  have hp : Refined q r d e b₀ A S := ⟨⟨h,h₁.early,hS,hh⟩,h₁,h₂⟩
  obtain ⟨n,hn⟩ := root_available h₁.early.min_q
  exact (hp.impossible hn).elim

end Candidate

end Full

end
end HMY
