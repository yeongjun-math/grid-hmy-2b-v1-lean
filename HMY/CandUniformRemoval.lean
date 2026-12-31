module

public import HMY.CandAlmostFree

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


lemma four_scales (hr : 10^6 ≤ r) :
    ∃ u : ℤ, 1 ≤ u ∧ ∃ m : ℤ, ∀ q : ℤ, m ≤ q →
      ∃ d e a b, Jump q r d e ∧ Jump q r e a ∧ Jump q r a b ∧ q ≤ u*d := by
  obtain ⟨v,hv,mv,h₁⟩ := three_scales hr
  obtain ⟨u,hu,mu,h₂⟩ := first_scale hr hv
  refine ⟨u,hu,max mv mu,?_⟩
  intro q hq
  obtain ⟨e,a,b,he,ha,hv'⟩ := h₁ q (by omega)
  obtain ⟨d,hd,hu',hd'⟩ := h₂ q (by omega)
  exact ⟨d,e,a,b,next_scale hd he.early hv' hd',he,ha,hu'⟩

/-- Finite removal in the entire interval, including the endpoint. -/
theorem uniform_removal :
    ∃ m : ℤ, 10^1850 ≤ m ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      {q : ℤ} {A : Board V V}, m ≤ q → Candidate q A →
      ∃ G, Simple G ∧ Enlarge G A ∧ 100*(target q - marks G) ≤ q := by
  obtain ⟨c,hc,hh⟩ := uniform_reduced
  let r := max c (10^1300)
  have hr : 10^1300 ≤ r := le_max_right _ _
  have hw : c ≤ r := le_max_left _ _
  obtain ⟨u,hu,k,hk⟩ := four_scales (r:=r) (by omega)
  obtain ⟨m,_,hm⟩ := hh u hu
  refine ⟨max (10^1850) (max m k),by omega,?_⟩
  intro V _ _ q A hq p
  obtain ⟨d,e,a,b,h₁,h₂,h₃,hd⟩ := hk q (by omega)
  obtain ⟨B,S,en,hB,hS⟩ := hm (by omega : m ≤ q) p hd h₁.early.le
  have zs := hB.settle h₁ (hS.trans (mul_le_mul_of_nonneg_right hw p.pos.le))
  obtain ⟨G,g,hg,hf⟩ := zs.free_subgraph h₂ h₃ hr (by omega)
  exact ⟨G,g,hg.trans en,hf⟩

end Full

end
end HMY
