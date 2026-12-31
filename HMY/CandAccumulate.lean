module

public import HMY.CandStep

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

lemma accumulating {t : ℤ} (ht : 1 ≤ t) (hr : 10^6 ≤ r) (a : ℕ) :
    ∃ u m : ℤ, 1 ≤ u ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      {q : ℤ} {A : Board V V} {S : Finset V}, m ≤ q → Protected q A S → (#S:ℤ) ≤ r*q →
      q^2 < t * (wt (tax A) + posSq q A) → (a:ℤ)*q ≤ 100*t*gainMass q A u := by
  induction a with
  | zero =>
    refine ⟨1,0,le_rfl,?_⟩
    intro V _ _ q A S _ _ _ _
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by omega) (sum_nonneg fun _ _ => neg_nn _ _ _)
  | succ a ih =>
    obtain ⟨u,m,hu,h⟩ := ih
    let w := r+10^5*u
    have hw : 10^6 ≤ w := by unfold w; omega
    obtain ⟨_,_,k,hk⟩ := first_scale hw ht
    let v := max u (1000*w^2*(100*t)^2)
    have hx : u ≤ v := le_max_left _ _
    refine ⟨v,max m k,hu.trans hx,?_⟩
    intro V _ _ q A S hq p hs hp
    obtain ⟨d,hd,_,he⟩ := hk q (by omega)
    have h₂ : 100*t*d ≤ q := by
      have ht' : 0 < t := by omega
      have ha := hd.raise (i:=0) (by decide)
      have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ t^2*d by have := hd.dp; positivity)
      linarith only [hb,he,mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith only [ht])
        hd.dp.le,mul_pos ht' hd.dp]
    have hn := p.step_charge ht hr hs hu (le_refl w) hd h₂ hx (le_max_right _ _) hp
    have hm := h (by omega : m ≤ q) p hs hp
    rw [Nat.cast_succ]
    linarith only [hn,hm]

/-- Uniform suppression of high codegrees and positive deficits.
The finite induction on mass replaces the extraction of a subsequence. -/
theorem global_tiny {t : ℤ} (ht : 1 ≤ t) (hr : 10^6 ≤ r) :
    ∃ m : ℤ, ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℤ} {A : Board V V} {S : Finset V},
      m ≤ q → Protected q A S → (#S:ℤ) ≤ r*q → t*(wt (tax A)+posSq q A) ≤ q^2 := by
  obtain ⟨u,m,_,h⟩ := accumulating ht hr (10000*t+1).toNat
  refine ⟨m,?_⟩
  intro V _ _ q A S hq p hs
  by_contra! hn
  have he := h hq p hs hn
  have ha : gainMass q A u ≤ 100*q :=
    (weight_total (neg_nn q A) (centers q A u)).trans p.neg_max
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ 10000*t+1)] at he
  linarith only [he,mul_le_mul_of_nonneg_left ha (show 0 ≤ t by omega),p.pos]

end Full

end
end HMY
