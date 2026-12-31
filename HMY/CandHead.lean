module

public import HMY.CandCollect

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

def centers (q : ℤ) (A : Board X X) (u : ℤ) :=
  univ.filter fun i => q ≤ u*negW q A i
def gainMass (q : ℤ) (A : Board X X) (u : ℤ) :=
  ∑ i ∈ centers q A u, negW q A i
def hold (A : Board X X) (S J : Finset X) := S ∪ J.biUnion A

lemma seal_hold (A : Board X X) (S J : Finset X) : seals A (hold A S J) J :=
  fun i hi _ hj => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hj⟩)

lemma center_inc {u v : ℤ} (hu : u ≤ v) : centers q A u ⊆ centers q A v := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans
    (mul_le_mul_of_nonneg_right hu (neg_nn q A i))⟩

lemma centers_out {u : ℤ} (hi : i ∉ centers q A u) : u*negW q A i < q :=
  lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma keep_small {u : ℤ} (h : ∀ i ∈ T, i ∉ centers q A u) (hn : 0 < q)
    (hm : negMass q A ≤ 100*q) :
    u * (∑ i ∈ T, (negW q A i)^2) ≤ 100*q^2 := by
  have hh (i : X) (hi : i ∈ T) : u*(negW q A i)^2 ≤ q*negW q A i := by
    linarith only [mul_le_mul_of_nonneg_right (centers_out (h i hi)).le (neg_nn q A i)]
  rw [mul_sum]
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ((weight_total (neg_nn q A) T).trans hm) hn.le]

namespace Candidate
variable (p : Candidate q A)
include p

lemma centers_size {u : ℤ} (hu : 1 ≤ u) : (#(centers q A u):ℤ) ≤ 100*u := by
  have hh := isum_lo (s:=centers q A u) fun _ hi => (mem_filter.mp hi).2
  rw [← mul_sum] at hh
  have h := (weight_total (neg_nn q A) (centers q A u)).trans p.neg_max
  apply (mul_le_mul_iff_left₀ p.pos).mp
  linarith only [hh,mul_le_mul_of_nonneg_left h (show 0 ≤ u by omega)]

lemma centers_in {u : ℤ} (_hu : 1 ≤ u) : centers q A u ⊆ defects q A := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro hf
  have h := (mem_filter.mp hi).2
  have := p.pos
  simp [negW,hf] at h
  omega

lemma hold_size (S J : Finset X) : (#(hold A S J):ℤ) ≤ (#S:ℤ)+102*q*(#J:ℤ) := by
  have he : (#(hold A S J):ℤ) ≤ (#S:ℤ)+#(J.biUnion A) := by
    exact_mod_cast card_union_le S (J.biUnion A)
  have h : (#(J.biUnion A):ℤ) ≤ ∑ i ∈ J, (#(A i):ℤ) := by
    exact_mod_cast (card_biUnion_le (s:=J) (t:=A))
  linarith only [he,h,isum_hi (s:=J) (fun i _ => p.deg_bound i)]

end Candidate

end Full

end
end HMY
