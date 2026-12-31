module

public import HMY.CandPeripheral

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


def smear (q : ℤ) (A : Board X X) (x i : X) :=
  ∑ j ∈ (A i).erase x, gap q A j
lemma smear_nn (q : ℤ) (A : Board X X) (x i : X) : 0 ≤ smear q A x i :=
  sum_nonneg fun _ _ => gap_nn _ _ _

lemma tile_around (hd : Sym D) (hs : x ∈ S) (ht : x ∈ T) :
    tile D S T = D x x + stripe D (S.erase x) x + stripe D (T.erase x) x +
      tile D (S.erase x) (T.erase x) := by
  have he : tile D S T = stripe D T x + tile D (S.erase x) T :=
    (add_sum_erase S (stripe D T) hs).symm
  have hh : tile D T (S.erase x) =
      stripe D (S.erase x) x + tile D (T.erase x) (S.erase x) :=
    (add_sum_erase T (stripe D (S.erase x)) ht).symm
  have hl : stripe D T x = D x x + stripe D (T.erase x) x :=
    (add_sum_erase T (D x) ht).symm
  rw [he,tile_flip hd (S.erase x) T,hh,tile_flip hd (T.erase x) (S.erase x),hl]
  ring

namespace Localized
variable (p : Localized q d A x)
include p

lemma smear_count : ∑ i ∈ A x, smear q A x i ≤ 606*d*q := by
  have he (i : X) (hi : i ∈ A x) :
      smear q A x i = load A (gap q A) i - gap q A x := by
    unfold load smear
    rw [← add_sum_erase _ _ (p.swap hi)]; ring
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [p.drift]

lemma rise (hi : i ∈ A x) : c q A i ≤ f q A x + smear q A x i := by
  rw [sym_degree p.sym,load,← add_sum_erase _ _ (p.swap hi)]
  exact add_le_add_right (sum_le_sum fun _ _ => le_abs_self _) _

lemma fringe (hi : i ∈ A x) :
    stripe (debtMap q A) ((A i).erase x) x = -stripe (R A) (A x) i := by
  have he (j : X) (hj : j ∈ (A i).erase x) :
      debtMap q A x j = -R A x j := by
    obtain ⟨hn,ha⟩ := mem_erase.mp hj
    simp [debtMap,U,Ne.symm hn,not_missed hi (p.swap ha)]
  rw [p.local_symmetry hi,load,← add_sum_erase _ _ (p.swap hi),stripe,sum_congr rfl he]
  simp

lemma surround_lower (hi : i ∈ A x) (hj : j ∈ A x) :
    f q A x - stripe (R A) (A x) i - stripe (R A) (A x) j - peripheral q A x i j ≤
      surround A (debtMap q A) i j := by
  have ht : -tile (spill q A) ((A i).erase x) ((A j).erase x) ≤
      tile (debtMap q A) ((A i).erase x) ((A j).erase x) := by
    unfold tile stripe
    rw [← sum_neg_distrib]
    apply sum_le_sum; intro u _
    rw [← sum_neg_distrib]
    exact sum_le_sum fun _ _ => spill_bound _ _ _ _
  rw [surround,tile_around (debt_sym q A) (p.swap hi) (p.swap hj),debt_diag,p.fringe hi,p.fringe hj]
  unfold peripheral
  linarith only [ht]

end Localized

end Full

end
end HMY
