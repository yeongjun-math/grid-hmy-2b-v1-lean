module

public import HMY.CandSettle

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


/-- Squared Frobenius norm, column sum and inner product on finite rectangles. -/
def area (D : Wt X) (S T : Finset X) := ∑ i ∈ S, ∑ j ∈ T, (D i j)^2
def col (D : Wt X) (S : Finset X) (j : X) := ∑ i ∈ S, D i j
def innerOn (D E : Wt X) (S T : Finset X) := ∑ i ∈ S, ∑ j ∈ T, D i j * E i j
def block (A : Board X X) (S : Finset X) (D : Wt X) : Wt X :=
  fun i j => ∑ v ∈ S, line A i v * D v j

lemma area_nn (D : Wt X) (S T : Finset X) : 0 ≤ area D S T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma area_mono (hs : S ⊆ L) (ht : T ⊆ J) (D : Wt X) : area D S T ≤ area D L J :=
  tile_mono (D:=fun i j => (D i j)^2) (fun _ _ => sq_nonneg _) hs ht
lemma area_tp (D : Wt X) (S T : Finset X) : area (tp D) S T = area D T S :=
  sum_comm
lemma area_sym (h : Sym D) (S T : Finset X) : area D S T = area D T S := by
  rw [← area_tp D T S]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (· ^ 2) (h _ _)
lemma area_cut (D : Wt X) (S T : Finset X) :
    area D (univ \ S) T + area D S T = area D univ T := sum_sdiff (subset_univ _)
lemma area_split (D : Wt X) (S T : Finset X) :
    area D S (univ \ T) + area D S T = area D S univ := by
  rw [← area_tp D (univ \ T),← area_tp D T,area_cut,area_tp]
lemma area_cols (D : Wt X) (S T : Finset X) :
    area D S T = ∑ j ∈ T, ∑ i ∈ S, (D i j)^2 := sum_comm
lemma area_U (A : Board X X) (S T : Finset X) :
    area (U A) S T = tile (U A) S T := by simp only [area,tile,stripe,U_sq]
lemma area_R (A : Board X X) (S T : Finset X) :
    area (R A) S T = tile (tax A) S T + tile (R A) S T := by
  simp only [area,tile,stripe,tax,sum_sub_distrib,sub_add_cancel]
lemma tile_R_le (A : Board X X) (S T : Finset X) :
    tile (R A) S T ≤ area (R A) S T := by
  rw [area_R]; exact le_add_of_nonneg_left (tile_nn (tax_nn A) _ _)
lemma area_line (A : Board X X) (S T : Finset X) :
    area (line A) S T = tile (line A) S T := by simp only [area,tile,stripe,line,ind_sq]
lemma area_bit (A : Board X X) (S T : Finset X) :
    area (bit A) S T = tile (bit A) S T := by simp only [area,tile,stripe,bit,ind_sq]

lemma innerOn_cs (D E : Wt X) (S T : Finset X) :
    (innerOn D E S T)^2 ≤ area D S T * area E S T := matrix_cs S T D E
lemma col_eq (h : Sym D) (S : Finset X) (j : X) :
    col D S j = stripe D S j := sum_congr rfl fun _ _ => h _ _
lemma col_tile (D : Wt X) (S T : Finset X) :
    ∑ j ∈ T, col D S j = tile D S T := sum_comm
lemma col_nn (h : nn D) (S : Finset X) (j : X) : 0 ≤ col D S j :=
  sum_nonneg fun _ _ => h _ _
lemma cs_slice (S : Finset X) (u : X → ℤ) :
    (∑ i ∈ S, u i)^2 ≤ (#S:ℤ)*∑ i ∈ S, (u i)^2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => 1) u

lemma square_cost (S : Finset X) (u : X → ℤ) (hn : ∀ i, 0 ≤ u i)
    (hc : ∀ i ∈ S, u i ≤ h) : ∑ i ∈ S, (u i)^2 ≤ h*∑ i ∈ S, u i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (hc i hi) (hn i)

end Full

end
end HMY
