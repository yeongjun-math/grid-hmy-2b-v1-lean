module

public import HMY.CandWalkFourth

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


def links (A : Board X X) (i : X) := univ.filter fun j => 0 < R A i j
def bit (A : Board X X) : Wt X := fun i j => ind (links A i) j
def linkDegree (A : Board X X) (T : Finset X) (i : X) := stripe (bit A) T i
def remain (A : Board X X) (T : Finset X) (v : X) := T \ links A v
def skip (A : Board X X) (T : Finset X) (i j : X) :=
  (#(remain A T i ∩ remain A T j):ℤ)
def shade (A : Board X X) (T : Finset X) (i : X) :=
  tile (bit A) (remain A T i) (remain A T i)
def mass3 (A : Board X X) (T : Finset X) :=
  ∑ i ∈ T, ∑ j ∈ T, bit A i j * skip A T i j

lemma in_links : j ∈ links A i ↔ 0 < R A i j := by simp [links]
lemma links_flip : j ∈ links A i ↔ i ∈ links A j := by
  rw [in_links,in_links,flip_R]
lemma bit_sym (A : Board X X) : Sym (bit A) := by
  intro i j; simp only [bit,ind,in_links,flip_R A i j]
lemma bit_nn (A : Board X X) : nn (bit A) := fun _ _ => ind_nn _ _
lemma bit_le (A : Board X X) (i j : X) : bit A i j ≤ 1 := ind_le _ _
lemma bit_bounds (A : Board X X) (i j : X) :
    bit A i j ≤ R A i j ∧ R A i j ≤ bit A i j + tax A i j := by
  rw [bit,ind]
  split
  next h => exact ⟨in_links.mp h,tax_self _ _ _⟩
  next h =>
    have := mt in_links.mpr h
    have := R_nn A i j; have := tax_nn A i j; omega
lemma bit_tile (A : Board X X) (T : Finset X) :
    tile (bit A) T T ≤ tile (R A) T T ∧ tile (R A) T T ≤ tile (bit A) T T + wt (tax A) := by
  constructor
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => (bit_bounds A i j).1
  have hh := sum_le_sum (s:=T) fun i _ => sum_le_sum (s:=T) fun j _ => (bit_bounds A i j).2
  simp only [sum_add_distrib] at hh
  exact hh.trans (add_le_add_right (tile_le (tax_nn _) T T) _)

lemma deg_bits (A : Board X X) (T : Finset X) (i : X) :
    linkDegree A T i = (#(T ∩ links A i):ℤ) := by
  rw [linkDegree,stripe,inter_comm T,card_inter_sum]
  rfl
lemma deg_cap (A : Board X X) (T : Finset X) (i : X) : linkDegree A T i ≤ (#T:ℤ) := by
  rw [deg_bits]; exact Int.ofNat_le.mpr (card_le_card inter_subset_left)
lemma deg_rem (A : Board X X) (T : Finset X) (i : X) :
    (#(remain A T i):ℤ) + linkDegree A T i = (#T:ℤ) := by
  rw [deg_bits,remain]
  exact_mod_cast card_sdiff_add_card_inter T (links A i)
lemma missing_mass (A : Board X X) (T : Finset X) :
    ∑ v ∈ T, shade A T v = mass3 A T := by
  have hs (i j : X) : skip A T i j = ∑ v ∈ T,
      ind (remain A T i) v * ind (remain A T j) v := by
    rw [inc_sum,inter_eq_right.mpr (show remain A T i ⊆ T from sdiff_subset),
      skip,inter_comm,card_inter_sum]; rfl
  have hh (v : X) (hv : v ∈ T) (i : X) (hi : i ∈ T) :
      ind (remain A T i) v = ind (remain A T v) i := by
    simp only [ind,remain,mem_sdiff,hv,hi,true_and,links_flip (j:=v) (i:=i)]
  have ht (v : X) (hv : v ∈ T) :
      shade A T v = ∑ i ∈ T, ∑ j ∈ T,
        bit A i j * (ind (remain A T i) v * ind (remain A T j) v) := by
    have he (i : X) (hi : i ∈ T) : (∑ j ∈ T,
        bit A i j * (ind (remain A T i) v * ind (remain A T j) v)) =
        ind (remain A T v) i * stripe (bit A) (remain A T v) i := by
      have hf (j : X) (hj : j ∈ T) : bit A i j *
          (ind (remain A T i) v * ind (remain A T j) v) =
          ind (remain A T v) i * (ind (remain A T v) j * bit A i j) := by
        rw [hh v hv i hi,hh v hv j hj]; ring
      rw [sum_congr rfl hf,← mul_sum,inc_sum,
        inter_eq_right.mpr (show remain A T v ⊆ T from sdiff_subset)]
      rfl
    rw [sum_congr rfl he,inc_sum,inter_eq_right.mpr (show remain A T v ⊆ T from sdiff_subset)]
    rfl
  rw [sum_congr rfl ht,mass3]
  simp_rw [hs,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

end Full

end
end HMY
