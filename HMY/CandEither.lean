module

public import HMY.CandDoubleEnd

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

theorem either_cover (hq : 10^1500 ≤ q) :
    Covered (R A) (10^1362*q) ∨ Covered (U A) (10^1362*q) := by
  obtain ⟨S,hs,hf,hr,hu⟩ := p.both_sparse (by omega)
  have hs' : 10^10*(10^40)^2*(#S:ℤ) ≤ q^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hq p.pos.le,p.pos]
  have hq' : 10^12*(10^40)^3 ≤ q := by omega
  have h₀ : (#S:ℤ)+10^11*(10^40)^2*q ≤ 10^1362*q := by have := p.pos; omega
  rcases p.dichotomy (Or.inl rfl) hr (by norm_num) hs' hq' with ⟨B,hB,h⟩|h₁
  · exact Or.inl ⟨B,hB.trans h₀,h⟩
  rcases p.dichotomy (Or.inr rfl) hu (by norm_num) hs' hq' with ⟨B,hB,h⟩|h₂
  · exact Or.inr ⟨B,hB.trans h₀,h⟩
  let L := univ \ S
  let T := far A (R A) L ∩ far A (U A) L
  have ht : (#(L \ T):ℤ) ≤ (#(L \ far A (R A) L):ℤ) + #(L \ far A (U A) L) := by
    apply cover_card
    intro x hx
    simp only [T,mem_sdiff,mem_inter] at hx ⊢
    tauto
  have g : Double q A S T := ⟨p,hf,hr,hu,inter_subset_left,inter_subset_right⟩
  have hh := g.spread
  unfold leftover at hh
  have hl := size_cut S
  have hp := cut_bound L T
  unfold L at ht hp
  exfalso
  linarith only [ht,hp,hl,h₁,h₂,hh,p.order,hs,mul_le_mul_of_nonneg_right hq p.pos.le,p.pos]

end Candidate

end Full

end
end HMY
