module

public import HMY.CandUniformReduced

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


namespace Reduced
variable (p : Reduced q d A S)
include p

lemma pos : 0 < q := by have := p.large; omega

lemma sz : (Fintype.card X:ℤ) = q^2+q+1+0 := by rw [p.order,add_zero]

lemma n_le : (Fintype.card X:ℤ) ≤ 2*q^2 := by rw [p.order]; nlinarith [p.large]

lemma sym : dual A = A := p.plain.sym

lemma adj : i ∈ A j ↔ j ∈ A i := sym_mem p.sym

lemma swap (h : i ∈ A j) : j ∈ A i := p.plain.flip h

lemma gram_bound : ∑ i, ∑ j, (errorGram q A i j)^2 ≤ (3*q)^2 := by
  rw [error_total p.plain p.sz]
  have hq := p.pos
  nlinarith only [p.cycles_max,mul_le_mul_of_nonneg_left p.highF
    (show 0 ≤ 2*q+1 by omega),p.large]

lemma norm (v : X → ℤ) :
    ∑ i, (load A v i)^2 ≤ (∑ i, v i)^2 + 4*q*∑ i, v i^2 := by
  have ht := norm_signed p.plain q (by have := p.pos; omega : 0 ≤ 3*q) p.gram_bound v
  rwa [show q+3*q = 4*q by ring] at ht

lemma between (S T : Finset X) :
    (∑ i ∈ S, (#(A i ∩ T):ℤ))^2 ≤ (#S:ℤ) * ((#T:ℤ)^2 + 4*q*(#T:ℤ)) := by
  have h := p.norm (ind T)
  simp_rw [ind_sq,sum_ind,load_ind] at h
  exact (cs_on _ _).trans (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _))

lemma signed (i : X) : (#(miss A i):ℤ) = q*f q A i + c q A i + errors A i := by
  simpa using signed_degree p.plain p.sz i

lemma touch_norm (T : Finset X) :
    ∑ i, (touch A T i)^2 ≤ (#T:ℤ)^2 + 4*q*(#T:ℤ) := by
  have h := p.norm (ind T)
  simp_rw [ind_sq,sum_ind,load_ind] at h
  exact h

lemma c_bound (i : X) : |c q A i| ≤ 204*q := by
  rw [sym_degree p.sym,load]
  exact ((abs_sum_le_sum_abs _ _).trans (weight_total (gap_nn q A) _)).trans p.gap_total

lemma comm (i j : X) :
    rot A (R A) i j - rot A (U A) i j =
      if j ∈ A i then 0 else f q A i - f q A j := by
  have h := walk_signed p.plain q i j
  rw [rot,rot,left_R,left_R,left_U,left_U]
  split at h <;> rename_i hm
  · rw [ite_eq_left hm]; omega
  rw [ite_eq_right hm]; omega

lemma comm_zero (hi : f q A i = 0) (hj : f q A j = 0) :
    rot A (R A) i j = rot A (U A) i j := by
  have h := p.comm i j
  simp only [hj,hi,sub_self,ite_self] at h
  exact sub_eq_zero.mp h

lemma deg_bound (i : X) : (#(A i):ℤ) ≤ q+1+d := by
  have := (abs_le.mp (p.cap i)).1
  rw [deg_f q A i]; omega

lemma energy : ∑ i, (f q A i)^2 ≤ 204*d*q := by
  have hh (i : X) (_ : i ∈ univ) : (f q A i)^2 ≤ d*gap q A i := by
    rw [← sq_abs]
    simpa only [gap,sq] using mul_le_mul_of_nonneg_right (p.cap i) (gap_nn q A i)
  have ht := sum_le_sum hh
  rw [← mul_sum] at ht
  change _ ≤ d*gaps q A at ht
  have hd : 0 ≤ d := by
    have hs : 0 < Fintype.card X := by
      have he := p.order
      have hq := p.pos
      have hh := sq_nonneg q
      omega
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hs
    exact (gap_nn q A x).trans (p.cap x)
  linarith only [ht,mul_le_mul_of_nonneg_left p.gap_total hd]

end Reduced

end Full

end
end HMY
