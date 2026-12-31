module

public import HMY.CandCross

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

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma impossible (hn : Root q n) : False := by
  let P := club q A S ∩ coreSet q A S
  let a := min (q+1) ((1001*q)/1000 - (#P:ℤ))
  have hs : (#P:ℤ) ≤ (#(club q A S):ℤ) := by exact_mod_cast card_le_card inter_subset_left
  have hk : (#P:ℤ) ≤ q+3*b₀ := hs.trans p.club_size
  have hm : 0 ≤ a := by unfold a; have := p.bdeep; have := p.pos; omega
  have he : a ≤ q+1 := min_le_left _ _
  have hh : 1000*(a+(#P:ℤ)) ≤ 1001*q := by unfold a; omega
  have hf (i : X) (_ : i ∈ loose q A S) : reserve q A (trimmed q A S) i ≤ a := by
    have h := p.reserve_point i
    change 1000*(reserve q A (trimmed q A S) i + (#P:ℤ)) ≤ 1001*q at h
    have hu := reserve_le q A (trimmed q A S) i
    unfold a
    omega
  have hi : coreSet q A S \ P = coreSet q A S \ club q A S := by unfold P; ext; simp
  have h := p.roof.separate hn (show P ⊆ coreSet q A S from inter_subset_right)
  rw [hi] at h
  have h₁ := p.trace_P (show P ⊆ club q A S from inter_subset_left)
  have h₂ := p.new_holes.offset p.new_size (small_parts q A S).1 (small_parts q A S).2 hn hm he hf
  unfold P at h h₁ hh hk
  linarith only [h,h₁,h₂,p.cross_cost hn,p.reserve_sparse hn,p.few_isolated hn,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ n by have := hn.pos; omega),
    mul_le_mul_of_nonneg_right (p.tiny_n hn) p.pos.le,p.pos,hk,p.bdeep]

end Refined

end Full

end
end HMY
