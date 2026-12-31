module

public import HMY.CandReduce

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


/-- A uniform linear cover after pruning. The cover constant is independent
of the desired relative error 1/u. -/
theorem uniform_reduced :
    ∃ b : ℤ, 10^6 ≤ b ∧ ∀ u : ℤ, 1 ≤ u → ∃ m : ℤ,
      10^1500 ≤ m ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {q d : ℤ}
      {A : Board V V}, m ≤ q → Candidate q A → q ≤ u*d → d ≤ q →
        ∃ B T, Enlarge B A ∧ Reduced q d B T ∧ (#T:ℤ) ≤ b*q := by
  obtain ⟨b,m,hb,hm,hh⟩ := uniform_cover
  refine ⟨b+406,by omega,?_⟩
  intro u hu
  let r := 10^20 + 100*u
  have hr : 10^6 ≤ r := by unfold r; omega
  obtain ⟨t,ht,k,hk⟩ := three_scales hr
  obtain ⟨a,ha⟩ := local_inputs ht hu (r:=b+202) (by omega)
  refine ⟨max (max m k) a,by omega,?_⟩
  intro V _ _ q d A hq p hn hd
  obtain ⟨S,hs,hc⟩ := p.protection (hh (by omega : m ≤ q) p)
  obtain ⟨l,e,_,h,_,ht'⟩ := hk q (by omega)
  have hl₁ : 10^20*l ≤ q := by
    linarith only [h.early.tiny (i:=1) (by decide),
      mul_le_mul_of_nonneg_right (show 10^20 ≤ r by unfold r; omega) h.dp.le,h.dp]
  obtain ⟨pt,ph⟩ := ha (by omega : a ≤ q) hs hc hl₁ ht'
  obtain ⟨B,T,en,pb,hnT⟩ := hs.dispose hu (by unfold r; omega : 100*u ≤ r) h hn hd pt ph
  exact ⟨B,T,en,pb,by linarith only [hnT,hc]⟩

end Full

end
end HMY
