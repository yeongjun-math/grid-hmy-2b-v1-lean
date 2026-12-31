module

public import HMY.CandLocalInput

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


theorem local_inputs {t u : ℤ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hr : 10^6 ≤ r) :
    ∃ m : ℤ, ∀ {V : Type} [Fintype V] [DecidableEq V] {q d : ℤ}
      {A : Board V V} {S : Finset V}, m ≤ q → Protected q A S → (#S:ℤ) ≤ r*q →
      10^20*d ≤ q → q ≤ t*d → Tiny q d A ∧ ∀ x ∈ centers q A u, Localized q d A x := by
  let v := max u (1000*r^2*(10^8*t)^2)
  have huv : u ≤ v := le_max_left _ _
  have hv : 1000*r^2*(10^8*t)^2 ≤ v := le_max_right _ _
  let w := r+10^5*v+t
  have hw : 10^6 ≤ w := by unfold w; omega
  obtain ⟨z,hz,l,hl⟩ := first_scale hw (w:=1) le_rfl
  obtain ⟨a,ha⟩ := global_tiny (t:=z^2) (one_le_pow₀ hz) hr
  refine ⟨max a l,?_⟩
  intro V _ _ q d A S hq p hs hd hh
  obtain ⟨e,h,he,_⟩ := hl q (by omega)
  have pt : Tiny q e A := by
    refine ⟨p.toCandidate,h.d1,?_⟩
    apply (mul_le_mul_iff_right₀ (show 0 < z^2 by positivity)).mp
    linarith only [ha (by omega : a ≤ q) p hs,pow_le_pow_left₀ p.pos.le he 2]
  have he' : e ≤ d := by
    apply (mul_le_mul_iff_right₀ (show 0 < t by omega)).mp
    linarith only [h.tiny (i:=1) (by decide),hh,mul_le_mul_of_nonneg_right
      (show t ≤ w by unfold w; omega) h.dp.le,mul_pos h.rp h.dp]
  exact ⟨pt.increase he',fun x hx => p.to_local hr hs hu hx ht (le_refl w) hv huv pt h hd hh⟩

end Full

end
end HMY
