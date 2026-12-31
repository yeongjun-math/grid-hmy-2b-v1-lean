module

public import HMY.Extremal
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
He, Ma and Yang, "Stability and supersaturation of 4-cycles",
arXiv:1912.00986v1, Conjecture 10.2.

The types in the final statement are natural numbers. The set edgeSpectrum n
consists of attainable edge counts on Fin n in a symmetric, loopless graph
with no four distinct vertices joined cyclically. IsGreatest includes
attainment as well as the upper bound. There is no external stability
hypothesis or hypothesis on the existence of a plane.
-/

@[expose] public section

namespace HMY

theorem he_ma_yang :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2 : ℕ)^a
      IsGreatest (edgeSpectrum (q^2+q+2)) (q*(q+1)^2/2+2) := by
  classical
  obtain ⟨a₀,h⟩ := for_powers
  refine ⟨max 1 a₀,?_⟩
  intro a ha
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  apply via_field (GaloisField 2 a) (h a (by omega))
  rw [← Nat.card_eq_fintype_card,GaloisField.card 2 a (by omega)]

end HMY
