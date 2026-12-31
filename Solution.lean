module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Bounds.Defs
public import HMY.EvenFull
/-!
# Sharp four-cycle supersaturation and equality

We count unoriented four-cycles, allowing chords. Each cycle has
four starting points and two directions. The degree sum is twice the
edge count. The lower bound for even orders makes no existence assertion.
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
  exact HMY.full_interval

/-- Theorem 1.2. The cutoff is existential. For a general even order
the lower bound and classification do not imply attainment. -/
theorem even_full_classification :
    ∃ m : ℤ, ∀ q : ℤ, m ≤ q → 2 ∣ q → classifies q := by
  obtain ⟨m,hm,main⟩ := HMY.even_full_classification
  refine ⟨m, ?_⟩
  intro q hq par V inst dec G t symmG diag size count lo hi
  have plain : HMY.Plain G :=
    ⟨HMY.sym_of_mem (fun i j h => (symmG j i).mp h),diag⟩
  have res := main hq par plain size count lo hi
  refine ⟨res.1, res.2.trans ?_⟩
  constructor
  · rintro ⟨Q,B,p,e,add⟩
    refine ⟨Q,B,fun _ _ => HMY.sym_mem p.l.sym,?_,p.l.free,?_,e,add.en,?_,add.once⟩
    · intro i
      have r := p.reg.1 i
      unfold HMY.f at r
      exact (sub_eq_zero.mp r).symm
    · intro i j
      exact ⟨fun h => ⟨p.l.en i h, fun z => p.l.simple.diag i (z ▸ h)⟩,
        fun h => p.l.off h.1 h.2⟩
    · intro i j h n
      simpa only [HMY.loops, mem_filter, mem_univ, true_and] using add.ends i j h n
  · rintro ⟨Q,B,s,r,free,off,e,en,ends,once⟩
    have inc : HMY.Enlarge Q B := fun i j h => ((off i j).mp h).1
    have sb : HMY.dual B = B := HMY.sym_of_mem (fun i j h => (s j i).mp h)
    have simpQ : HMY.Simple Q := by
      refine ⟨HMY.sym_of_mem ?_, fun i h => ((off i i).mp h).2 rfl, ?_⟩
      · intro i j h
        obtain ⟨hB,hne⟩ := (off j i).mp h
        exact (off i j).mpr ⟨(s j i).mp hB, Ne.symm hne⟩
      · intro i j h
        exact le_trans (card_le_card (inter_subset_inter (inc i) (inc j))) (free i j h)
    have reg : HMY.Regular q B := by
      have rows : ∀ i, HMY.f q B i = 0 := fun i => sub_eq_zero.mpr (r i).symm
      exact ⟨rows, by rw [sb]; exact rows⟩
    have large : 8 ≤ q := le_trans ((by decide : (8 : ℤ) ≤ 10^1).trans (pow_le_pow_right₀ (by decide) (by decide : (1 : ℕ) ≤ 1850))) (hm.trans hq)
    have plane : HMY.PlaneData q Q B :=
      ⟨large,par,size,⟨simpQ,free,sb,inc,fun {i j} h n => (off i j).mpr ⟨h,n⟩⟩,reg⟩
    refine ⟨Q,B,plane,e,en,?_,once⟩
    intro i j h n
    simpa only [HMY.loops, mem_filter, mem_univ, true_and] using ends i j h n

/-- Theorem 1.1. A common cutoff for attainment, the exact minimum
and the characterization of all minimizers at powers of two. -/
theorem powers_of_two :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2 : ℕ)^a
      let E := q*(q+1)^2/2
      (∀ t : ℕ, 2*t ≤ q →
        IsLeast (spectrum (q^2+q+1) (E+t)) (t*(q-1))) ∧ classifies (q : ℤ) := by
  obtain ⟨a₁,h₁⟩ := full_interval
  obtain ⟨m,hm⟩ := even_full_classification
  refine ⟨max (max a₁ 1) m.toNat, ?_⟩
  intro a ha
  have hb : a ≤ 2^a := by
    clear ha
    induction a with
    | zero => simp
    | succ j ih =>
      have := Nat.two_pow_pos j
      rw [pow_succ]
      omega
  refine ⟨h₁ a (by omega), hm _ (by omega) ?_⟩
  cases a with
  | zero => omega
  | succ j =>
    refine ⟨↑((2:ℕ)^j), ?_⟩
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]

end GridHMY
