module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Bounds.Defs
/-!
# Sharp four-cycle supersaturation and equality

We count unoriented four-cycles, allowing chords. Each cycle has
four starting points and two directions. The degree sum is twice the
edge count. The lower bound for even orders makes no existence assertion.

The three proof placeholders in this statement file are intentional.
The zero placeholder count in the metadata refers to the solution.
-/

@[expose] public section

namespace GridHMY
open Finset

/-- Cycle counts on n labelled vertices with m edges. The two diagonally
opposite pairs must be distinct. Loops are forbidden, chords are allowed. -/
def spectrum (n m : ℕ) : Set ℕ :=
  {c | ∃ G : Fin n → Finset (Fin n),
    (∀ i j, j ∈ G i ↔ i ∈ G j) ∧ (∀ i, i ∉ G i) ∧
    (∑ i, #(G i)) = 2 * m ∧
    #((univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun z =>
      z.2.1 ∈ G z.1 ∧ z.2.2.1 ∈ G z.2.1 ∧ z.2.2.2 ∈ G z.2.2.1 ∧
      z.1 ∈ G z.2.2.2 ∧ z.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2) = 8 * c}

/-- The host Q is the off-diagonal part of a symmetric incidence matrix B
with q+1 entries per row and at most one common entry for distinct rows.
On q²+q+1 points, counting pairs gives exactly one such entry. The diagonal
of B marks the absolute points. The prescribed edge counts determine the
number of added edges, and the last condition makes them a matching. -/
def matchingExtension {V : Type} [Fintype V] [DecidableEq V] (q : ℤ)
    (G : V → Finset V) : Prop :=
  ∃ Q B : V → Finset V,
    (∀ i j, j ∈ B i ↔ i ∈ B j) ∧
    (∀ i, (#(B i) : ℤ) = q + 1) ∧
    (∀ i j, i ≠ j → #(B i ∩ B j) ≤ 1) ∧
    (∀ i j, j ∈ Q i ↔ j ∈ B i ∧ j ≠ i) ∧
    (∑ i, (#(Q i) : ℤ)) = q*(q+1)^2 ∧
    (∀ i, Q i ⊆ G i) ∧
    (∀ i j, j ∈ G i → j ∉ Q i → i ∈ B i ∧ j ∈ B j) ∧
    (∀ i, #(G i \ Q i) ≤ 1)

/-- The lower bound and the two directions of the equality criterion
on arbitrary finite vertex types. No polarity or minimizer is assumed. -/
def classifies (q : ℤ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V) (t : ℤ),
    (∀ i j, j ∈ G i ↔ i ∈ G j) → (∀ i, i ∉ G i) →
    (Fintype.card V : ℤ) = q^2+q+1 →
    (∑ i, (#(G i) : ℤ)) = q*(q+1)^2 + 2*t →
    0 ≤ t → 2*t ≤ q →
    let c : ℤ := ((#((univ : Finset (V × V × V × V)).filter fun z =>
      z.2.1 ∈ G z.1 ∧ z.2.2.1 ∈ G z.2.1 ∧ z.2.2.2 ∈ G z.2.2.1 ∧
      z.1 ∈ G z.2.2.2 ∧ z.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2) / 8 : ℕ) : ℤ)
    t*(q-1) ≤ c ∧ (c = t*(q-1) ↔ matchingExtension q G)

/-- Minimum and attainment on the entire interval, including zero. -/
theorem full_interval :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2 : ℕ)^a
      let E := q*(q+1)^2/2
      ∀ t : ℕ, 2*t ≤ q →
        IsLeast (spectrum (q^2+q+1) (E+t)) (t*(q-1)) := by
  sorry

/-- Theorem 1.2. The cutoff is existential. For a general even order
the lower bound and classification do not imply attainment. -/
theorem even_full_classification :
    ∃ m : ℤ, ∀ q : ℤ, m ≤ q → 2 ∣ q → classifies q := by
  sorry

/-- Theorem 1.1. A common cutoff for attainment, the exact minimum
and the characterization of all minimizers at powers of two. -/
theorem powers_of_two :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2 : ℕ)^a
      let E := q*(q+1)^2/2
      (∀ t : ℕ, 2*t ≤ q →
        IsLeast (spectrum (q^2+q+1) (E+t)) (t*(q-1))) ∧ classifies (q : ℤ) := by
  sorry

end GridHMY
