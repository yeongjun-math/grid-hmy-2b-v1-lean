module

public import HMY.CandRelax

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


namespace Protected
variable (p : Protected q A S)
include p

lemma dispose {u : ℤ} (hu : 1 ≤ u) (hu' : 100*u ≤ r)
    (hz : Jump q r d e) (hn : q ≤ u*a₀) (hd : a₀ ≤ q)
    (ht : Tiny q d A) (hl : ∀ x ∈ centers q A u, Localized q d A x) :
    ∃ B T, Enlarge B A ∧ Reduced q a₀ B T ∧ (#T:ℤ) ≤ (#S:ℤ)+204*q := by
  let J := centers q A u
  have hj : (#J:ℤ) ≤ r := (p.centers_size hu).trans hu'
  have hs : 10^7*r*e ≤ a₀ := by
    apply (mul_le_mul_iff_right₀ (show 0 < u by omega)).mp
    linarith only [hz.late.tiny (i:=2) (by decide),hn,
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hz.rp.le hz.ep.le),
      mul_pos (pow_pos hz.rp 2) hz.ep]
  have hc : 300000*e+(#J:ℤ) ≤ a₀ := by
    have he := mul_le_mul_of_nonneg_right hz.big hz.ep.le
    linarith only [hs,he,hz.late.room₁,hj,hz.ep]
  obtain ⟨C,h⟩ := obtain_retained hl hz
  have ha : ∀ i ∉ J, negW q A i ≤ a₀ := by
    intro i hi
    exact (mul_le_mul_iff_right₀ (show 0 < u by omega)).mp ((centers_out hi).le.trans hn)
  have hm := h.tiny_degrees hz.late.d1 hc ha (fun i => (ht.max_pos i).trans hz.strict)
  have hx := h.rebalance p.toCandidate hz.late hj hs
  have ht₁ : wt (tax (retain A C)) ≤ a₀^2 :=
    (sub_tax_total h.sub).trans (ht.tax_low.trans (pow_le_pow_left₀ hz.dp.le
      (by have := hz.strict; have := hz.ep; omega) 2))
  obtain ⟨T,hT,hnT⟩ := p.reduce h.sub (cull_plain p.plain _) hd hx hm ht₁
  exact ⟨_,_,h.sub,hT,hnT⟩

end Protected

end Full

end
end HMY
