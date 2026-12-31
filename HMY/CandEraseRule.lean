module

public import HMY.CandBridgeEnergy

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


/-- Delete those edges inside S whose bridge count is at least q/2. -/
def burn (q : ℤ) (D : Wt X) (S : Finset X) : Board X X := fun i =>
  if i ∈ S then S.filter (fun j => q ≤ 2*D i j) else ∅
def erasures (q : ℤ) (D : Wt X) : Wt X := fun i j => if q ≤ 2*D i j then 1 else 0
def extinguish (q : ℤ) (A : Board X X) (S : Finset X) := cull A (burn q (bridge A S) S)

lemma mem_burn : j ∈ burn q D S i ↔ i ∈ S ∧ j ∈ S ∧ q ≤ 2*D i j := by
  by_cases h : i ∈ S <;> simp [burn,h]

lemma burn_price (q : ℤ) (D : Wt X) (S : Finset X) :
    marks (burn q D S) = tile (erasures q D) S S := by
  have he (i : X) (hi : i ∈ S) : (#(burn q D S i):ℤ) = stripe (erasures q D) S i := by
    simp [burn,hi,stripe,erasures]
  rw [marks,← tile_ss S (fun i hi => by simp [burn,hi])]
  exact sum_congr rfl he

lemma burn_loss (g : Plain A) (q : ℤ) (S : Finset X) :
    loss A (extinguish q A S) ≤ tile (erasures q (bridge A S)) S S := by
  rw [← burn_price,← sheet_card]
  apply Int.ofNat_le.mpr
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  simp only [mem_sheet] at ha hb ⊢
  by_contra he
  apply hb
  refine in_cull.mpr ⟨ha,he,?_⟩
  intro hc
  obtain ⟨hj,hi,ht⟩ := mem_burn.mp hc
  rw [bridge_sym g S j i] at ht
  exact he (mem_burn.mpr ⟨hi,hj,ht⟩)

lemma burn_scalar {a b z : ℤ} (hq : 0 < q) (han : 0 ≤ a) (ha : a ≤ q+1)
    (hb : b ≤ a) (he : q ≤ 2*a → b = 0)
    (hz : z = if q ≤ 2*a then 1 else 0) :
    q^2*z + 2*q*b ≤ q*a + 2*((q+1)*a-a^2) := by
  by_cases h : q ≤ 2*a
  · rw [he h,hz,ite_eq_left h]
    linarith only [mul_nonneg (show 0 ≤ 2*a-q by omega) (show 0 ≤ q+1-a by omega),hq]
  rw [hz,ite_eq_right h]
  linarith only [mul_le_mul_of_nonneg_left hb hq.le,
    mul_nonneg han (show 0 ≤ q-2*a by omega),han]

lemma burn_point (g : Plain A) (hq : 0 < q) (h : uniqueOn A (univ \ S))
    (hu : ∀ i, touch A (univ \ S) i ≤ q+1) (hi : i ∈ S) (hj : j ∈ S) :
    q^2*erasures q (bridge A S) i j + 2*q*bridge (extinguish q A S) S i j ≤
    q*bridge A S i j + 2*((q+1)*bridge A S i j - (bridge A S i j)^2) := by
  apply burn_scalar hq (bridge_nn A S i j) ((bridge_cap g h i hj).trans (hu i))
    (sub_bridge (cull_sub _ _) S i j) _ rfl
  intro he
  exact bridge_off S (fun hc => (in_cull.mp hc).2.1 (mem_burn.mpr ⟨hi,hj,he⟩))

end Full

end
end HMY
