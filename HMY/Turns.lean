module

public import HMY.RegularMatrix
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

/-- Nonbacktracking motion on the two flags at each point.
    No orientation is fixed on the components. -/
structure Turn (D : Board X X) where
  T : Equiv.Perm (X × Bool)
  first : ∀ i, D i = {(T (i,false)).1,(T (i,true)).1}
  dif : ∀ i, (T (i,false)).1 ≠ (T (i,true)).1
  next : ∀ e, D (T e).1 = {e.1,(T (T e)).1}
  turn : ∀ e, e.1 ≠ (T (T e)).1

variable {D : Board X X}

theorem turn_exists (hs : dual D = D) (hd : ∀ i, #(D i) = 2) : Nonempty (Turn D) := by
  classical
  have each (i : X) : ∃ f : Bool → X, f false ≠ f true ∧ D i = {f false, f true} := by
    obtain ⟨a,b,hab,eq⟩ := card_eq_two.mp (hd i)
    exact ⟨fun x => if x then b else a,hab,eq⟩
  choose s hne he using each
  let H : X × Bool → X := fun e => s e.1 e.2
  let step : X × Bool → X × Bool :=
    fun e => (H e, if s (H e) false = e.1 then true else false)
  have hhead (e : X × Bool) : (step e).1 = H e := rfl
  have mem (e : X × Bool) : H e ∈ D e.1 := by
    rw [he]
    rcases e with ⟨i,b⟩
    cases b <;> simp [H]
  have back (e : X × Bool) : e.1 ∈ D (H e) := by
    have h := mem_dual.mpr (mem e)
    rwa [hs] at h
  have turn (e : X × Bool) : e.1 ≠ H (step e) := by
    change e.1 ≠ s (H e) (if s (H e) false = e.1 then true else false)
    split
    next h => exact h ▸ hne (H e)
    next h => exact Ne.symm h
  have both (e : X × Bool) : D (H e) = {e.1,H (step e)} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (back e) (singleton_subset_iff.mpr (mem (step e))))
    rw [hd,card_insert_of_notMem (by simp [turn e]), card_singleton]
  have hin : Function.Injective step := by
    intro e f h
    have h₁ : H e = H f := congrArg Prod.fst h
    have h₂ := back e
    rw [h₁,both f,mem_insert,mem_singleton] at h₂
    have h₃ : e.1 = f.1 := h₂.resolve_right (h ▸ turn e)
    rcases e with ⟨i,b⟩
    rcases f with ⟨j,c⟩
    change i = j at h₃
    subst j
    change s i b = s i c at h₁
    cases b <;> cases c <;> first | rfl | exact False.elim (hne _ h₁) | exact False.elim (hne _ h₁.symm)
  exact ⟨⟨Equiv.ofBijective step (Finite.injective_iff_bijective.mp hin),he,hne,both,turn⟩⟩

namespace Turn
variable (s : Turn D)

def atN (e : X × Bool) (r : ℕ) := ((s.T ^ r) e).1

@[simp] lemma at_zero (e : X × Bool) : s.atN e 0 = e.1 := by simp [atN]
@[simp] lemma at_one (e : X × Bool) : s.atN e 1 = (s.T e).1 := by simp [atN]
lemma next_at (e : X × Bool) (r : ℕ) : s.atN (s.T e) r = s.atN e (r+1) := by
  rw [atN,atN,pow_succ,Equiv.Perm.mul_apply]
lemma plus_at (e : X × Bool) (a b : ℕ) :
    s.atN ((s.T^a) e) b = s.atN e (a+b) := by
  rw [atN,atN,Nat.add_comm a b,pow_add,Equiv.Perm.mul_apply]

lemma neighbor_pair (e : X × Bool) (r : ℕ) :
    D (s.atN e (r+1)) = {s.atN e r,s.atN e (r+2)} ∧ s.atN e r ≠ s.atN e (r+2) := by
  simp only [atN,pow_succ',Equiv.Perm.mul_apply]
  exact ⟨s.next _,s.turn _⟩

/-- Count the two possible endpoints, with multiplicity, after r steps. -/
def lag (r : ℕ) : QM X :=
  Matrix.of fun i j => ∑ b : Bool, if s.atN (i,b) r = j then (1 : ℚ) else 0

lemma lag_mul (r : ℕ) (M : QM X) (i j : X) :
    (s.lag r * M) i j = ∑ b : Bool, M (s.atN (i,b) r) j := by
  simp only [Matrix.mul_apply,lag,Matrix.of_apply,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

lemma lag_trace (r : ℕ) (M : QM X) :
    (s.lag r * M).trace = ∑ e : X × Bool, M (s.atN e r) e.1 := by
  simp [Matrix.trace,Matrix.diag,lag_mul,Fintype.sum_prod_type]

lemma lag_zero : s.lag 0 = (2:ℚ) • (1 : QM X) := by
  ext i j
  by_cases he : i = j <;> simp [lag,he]

lemma lag_one : s.lag 1 = adj D := by
  ext i j
  have ne := s.dif i
  simp only [lag,Matrix.of_apply,Fintype.sum_bool,at_one,adj_apply,s.first,mem_insert,mem_singleton]
  by_cases h : j = (s.T (i,false)).1
  · subst j
    simp [ne.symm]
  by_cases ht : j = (s.T (i,true)).1
  · subst j
    simp [ne]
  simp [h,ht,Ne.symm h,Ne.symm ht]

lemma lag_step (r : ℕ) :
    s.lag (r+1) * adj D = s.lag r + s.lag (r+2) := by
  ext i j
  rw [lag_mul,Matrix.add_apply]
  unfold lag
  simp only [Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro b _
  obtain ⟨he,hne⟩ := s.neighbor_pair (i,b) r
  rw [adj_apply,he]
  by_cases h : j = s.atN (i,b) r
  · subst j
    simp [hne.symm]
  by_cases ht : j = s.atN (i,b) (r+2)
  · subst j
    simp [hne]
  simp [h,ht,Ne.symm h,Ne.symm ht]

lemma lag_two (r : ℕ) :
    s.lag (r+2) = s.lag (r+1) * adj D - s.lag r := by
  rw [lag_step,add_sub_cancel_left]

lemma commute (M : QM X) (h : M*adj D = adj D*M) (r : ℕ) :
    M * s.lag r = s.lag r * M := by
  induction r using Nat.twoStepInduction with
  | zero => rw [lag_zero,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  | one => rwa [lag_one]
  | more r ih₁ ih₂ =>
    rw [lag_two,Matrix.mul_sub,← Matrix.mul_assoc,ih₁,ih₂,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,h]

lemma period : 0 < orderOf s.T ∧ s.lag (2*orderOf s.T) = s.lag 0 ∧
    s.lag (2*orderOf s.T+1) = s.lag 1 := by
  have he : s.T ^ (2*orderOf s.T) = 1 := by rw [two_mul,pow_add,pow_orderOf_eq_one,one_mul]
  refine ⟨orderOf_pos _,?_,?_⟩ <;> ext <;> simp [lag,atN,pow_succ,he]

end Turn

end
end HMY
