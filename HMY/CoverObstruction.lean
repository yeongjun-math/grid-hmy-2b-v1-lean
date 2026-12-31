module

public import HMY.CandOutcome

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


open Removal
open Full

set_option exponentiation.threshold 10000

theorem uniform_cover :
    ∃ b m : ℤ, 10^6 ≤ b ∧ 10^1500 ≤ m ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℤ} {A : Board V V},
        m ≤ q → Candidate q A → Covered (R A) (b*q) := by
  obtain ⟨r,hr⟩ : ∃ r : ℤ, 10^1364 ≤ r := ⟨_,le_rfl⟩
  obtain ⟨u,hu,k,hk⟩ := three_scales (r:=r) (by omega)
  refine ⟨r+10^11*(2*u)^2, max (max k (10^1500)) (max (10^10*(2*u)^2*r) (10^12*(2*u)^3)),
    by linarith only [hr,sq_nonneg (2*u)],by omega,?_⟩
  intro V _ _ q A hq p
  obtain ⟨d,e,b,h₁,h₂,hw⟩ := hk q (by omega)
  exact p.cover hu (by omega) hr h₁ h₂ hw (by omega) (by omega)

/-- At the conjectured count or below the graph of pairs with more than one
common neighbor has a vertex cover of size O(q). Common neighbors are counted
in the entire original graph, including all vertices of the cover. -/
theorem cover_obstruction :
    ∃ b m : ℤ, 0 < b ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      {q t : ℤ} {G : Board V V},
      m ≤ q → 2 ∣ q → Plain G → (Fintype.card V:ℤ) = q^2+q+1 →
      marks G = target q + 2*t → 0 ≤ t → 2*t ≤ q → (copies G:ℤ) ≤ t*(q-1) →
      ∃ S : Finset V, (#S:ℤ) ≤ b*q ∧ ∀ i ∉ S, ∀ j ∉ S, i ≠ j → #(G i ∩ G j) ≤ 1 := by
  obtain ⟨b,m,hb,hm,h⟩ := uniform_cover
  refine ⟨b,m,by omega,?_⟩
  intro V _ _ q t G hq he g sz hG hn ht hc
  have p := candidate_of g (by omega : 10^210 ≤ q) he sz hG hn ht hc
  obtain ⟨S,hs,hS⟩ := h hq p
  refine ⟨S,hs,?_⟩
  intro i hi j hj hne
  have ha := R_le (G:=G) hne
  rw [hS i hi j hj] at ha
  omega


end
end HMY
