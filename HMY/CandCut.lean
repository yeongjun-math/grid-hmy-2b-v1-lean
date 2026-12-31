module

public import HMY.CandJump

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

def reserve (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :=
  q+1 - touch A (univ \ S) i
def term (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :=
  f q A i * reserve q A S i
def surplus (q : ℤ) (A : Board X X) (S : Finset X) := ∑ i ∈ S, term q A S i

structure Cut (q : ℤ) (A : Board X X) (S : Finset X) : Prop extends Candidate q A where
  reg : defects q A ⊆ S
  thin : Slim (R A) (univ \ S)

structure Holes (q : ℤ) (A : Board X X) (S : Finset X) : Prop extends Cut q A S where
  clear : ∀ i ∈ univ \ S, ∀ j ∈ univ \ S, U A i j = 0

structure SparseHoles (q r d : ℤ) (A : Board X X) (S : Finset X) : Prop extends Holes q A S where
  scale : Window q r d
  width : (#S:ℤ) ≤ r*q
  full : (#((univ \ S) \ far A (R A) (univ \ S)):ℤ) ≤ d*q

lemma touch_split (A : Board X X) (S : Finset X) (i : X) :
    touch A (univ \ S) i + touch A S i = (#(A i):ℤ) := by
  have hh := stripe_cut (line A) S i
  rw [stripe_line,stripe_line] at hh
  have he : row (line A) i = (#(A i):ℤ) := by simp [line,row,sum_ind]
  rwa [he] at hh

lemma reserve_eq (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :
    reserve q A S i = f q A i + touch A S i := by
  unfold reserve
  have := touch_split A S i
  rw [deg_f q A i] at this
  omega

lemma reserve_le (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :
    reserve q A S i ≤ q+1 := sub_le_self _ (touch_nn _ _ _)

lemma line_code (A : Board X X) (i j : X) :
    (#(A i ∩ A j):ℤ) = 1 + (if i=j then (#(A i):ℤ)-1 else 0) - U A i j + R A i j :=
  meet_signed A i j

lemma tile_ss {w : X → ℤ} (T : Finset X) (h : ∀ i ∉ T, w i = 0) :
    ∑ i ∈ T, w i = ∑ i, w i :=
  sum_subset (subset_univ _) fun i _ hi => h i hi

namespace Cut
variable (p : Cut q A S)
include p

lemma complete (hi : i ∈ univ \ S) : f q A i = 0 := gap_on p.reg hi
lemma full_deg (hi : i ∈ univ \ S) : (#(A i):ℤ) = q+1 := by rw [deg_f q A i,p.complete hi,sub_zero]

lemma roomy (i : X) : 0 ≤ reserve q A S i := sub_nonneg.mpr
  (p.outer_cap p.thin (fun _ hi => p.complete hi) i)

lemma partial_inc (i : X) : touch A (univ \ S) i ≤ q+1 :=
  p.outer_cap p.thin (fun _ hi => p.complete hi) i

lemma partial_code (hi : i ≠ j) : (#((A i ∩ A j) ∩ (univ \ S)):ℤ) ≤ 2 :=
  p.common_cap p.thin hi

lemma support_f : ∑ i ∈ S, f q A i = deficit q A := by
  apply tile_ss
  intro i hi; exact p.complete (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

lemma weigh : ∑ i ∈ univ \ S, c q A i = (q+1)*deficit q A - surplus q A S := by
  simp_rw [sym_degree p.sym]
  rw [load_sum,p.sym,← p.support_f,mul_sum,surplus,← sum_sub_distrib]
  have hh (i : X) (hi : i ∉ S) : f q A i * (#(A i ∩ (univ \ S)):ℤ) = 0 := by
    rw [p.complete (mem_sdiff.mpr ⟨mem_univ _,hi⟩),zero_mul]
  rw [← tile_ss S hh]
  apply sum_congr rfl
  intro i _
  unfold term reserve touch; ring

lemma aggregate :
    tile (U A) (univ \ S) univ = tile (R A) (univ \ S) univ +
      (q+1)*deficit q A - surplus q A S := by
  have hh (i : X) (hi : i ∈ univ \ S) :
      stripe (U A) univ i = stripe (R A) univ i + c q A i := by
    change row (U A) i = errors A i + _
    rw [hole_row,p.signed,p.complete hi,mul_zero,zero_add,add_comm]
  rw [tile,sum_congr rfl hh,sum_add_distrib,p.weigh,← tile]
  ring

lemma reserve_norm (S' : Finset X) {r : ℤ} (hr : 10^6 ≤ r) (hs : (#S':ℤ) ≤ r*q) :
    ∑ i, (reserve q A S' i)^2 ≤ 10*r^2*q^2 := by
  have he (i : X) : (reserve q A S' i)^2 ≤ 2*(f q A i)^2 + 2*(touch A S' i)^2 := by
    rw [reserve_eq]
    linarith only [sq_nonneg (f q A i - touch A S' i)]
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  have ht := (sq_le_sq₀ (Int.natCast_nonneg _) ((Int.natCast_nonneg _).trans hs)).mpr hs
  have hu : 6+8*r ≤ 8*r^2 := by nlinarith only [hr]
  linarith only [hh,p.f_square,p.touch_norm S',ht,mul_le_mul_of_nonneg_left hs p.pos.le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg q)]

end Cut

end Full

end
end HMY
