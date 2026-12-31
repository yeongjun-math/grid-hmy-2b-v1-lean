module

public import HMY.CandLocal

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
variable {e : ℤ}
set_option exponentiation.threshold 10000

def stripe (D : Wt X) (S : Finset X) (i : X) := ∑ j ∈ S, D i j
def tile (D : Wt X) (S T : Finset X) := ∑ i ∈ S, stripe D T i
def line (A : Board X X) : Wt X := fun i j => ind (A i) j
def front (A : Board X X) (D : Wt X) : Wt X := fun i j => ind (A i) j * D i j
def tax (A : Board X X) : Wt X := fun i j => (R A i j)^2 - R A i j
def both (A : Board X X) : Wt X := R A + U A

lemma line_sym (g : Plain A) : Sym (line A) := by
  intro i j
  simp [line,ind,sym_mem g.sym (i:=i)]

lemma line_nn (A : Board X X) : nn (line A) := fun _ _ => ind_nn _ _

lemma front_sym (g : Plain A) (h : Sym D) : Sym (front A D) := by
  intro i j
  change line A i j * D i j = line A j i * D j i
  rw [line_sym g i j,h i j]

lemma front_nn (A : Board X X) (h : nn D) : nn (front A D) :=
  fun i j => mul_nonneg (ind_nn _ _) (h i j)

lemma front_le (A : Board X X) (h : nn D) (i j : X) : front A D i j ≤ D i j := by
  simpa [front] using mul_le_mul_of_nonneg_right (ind_le (A i) j) (h i j)

lemma front_on (h : j ∈ A i) (D : Wt X) : front A D i j = D i j := by simp [front,ind,h]
lemma front_off (h : j ∉ A i) (D : Wt X) : front A D i j = 0 := by simp [front,ind,h]

lemma front_add (A : Board X X) (D E : Wt X) :
    front A (D+E) = front A D + front A E := by
  funext i j; simp [front,mul_add]

lemma both_sym (A : Board X X) : Sym (both A) := (R_sym _).add (U_sym _)
lemma both_nn (A : Board X X) : nn (both A) := fun _ _ =>
  add_nonneg (R_nn _ _ _) (U_nn _ _ _)
lemma tax_nn (A : Board X X) : nn (tax A) := fun _ _ => over_nn _

lemma stripe_nn (h : nn D) (S : Finset X) (i : X) : 0 ≤ stripe D S i :=
  sum_nonneg fun _ _ => h _ _
lemma tile_nn (h : nn D) (S T : Finset X) : 0 ≤ tile D S T :=
  sum_nonneg fun _ _ => stripe_nn h _ _
lemma stripe_mono (h : nn D) (hs : S ⊆ T) (i : X) :
    stripe D S i ≤ stripe D T i := weight_mono (h i) hs
lemma stripe_le (h : nn D) (S : Finset X) (i : X) : stripe D S i ≤ row D i :=
  weight_total (h i) _
lemma stripe_single (hd : nn D) (hj : j ∈ S) (i : X) : D i j ≤ stripe D S i :=
  single_le_sum (f:=D i) (fun _ _ => hd _ _) hj
lemma stripe_add (D E : Wt X) (S : Finset X) (i : X) :
    stripe (D+E) S i = stripe D S i + stripe E S i := by simp [stripe,sum_add_distrib]
lemma stripe_sub (D E : Wt X) (S : Finset X) (i : X) :
    stripe (D-E) S i = stripe D S i - stripe E S i := by simp [stripe,sum_sub_distrib]
lemma stripe_cut (D : Wt X) (S : Finset X) (i : X) :
    stripe D (univ \ S) i + stripe D S i = row D i := sum_sdiff (subset_univ _)
lemma stripe_line (A : Board X X) (S : Finset X) (i : X) :
    stripe (line A) S i = touch A S i := by rw [touch,card_inter_sum]; rfl
lemma stripe_front (A : Board X X) (D : Wt X) (S : Finset X) (i : X) :
    stripe (front A D) S i = stripe D (A i ∩ S) i := by
  unfold stripe front; rw [inc_sum,inter_comm]
lemma stripe_front_le (hd : nn D) (A : Board X X) (S : Finset X) (i : X) :
    stripe (front A D) S i ≤ stripe D S i := sum_le_sum fun _ _ => front_le A hd _ _
lemma tile_flip (h : Sym D) (S T : Finset X) : tile D S T = tile D T S := by
  unfold tile stripe
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _
lemma tile_mono (hd : nn D) (hs : S ⊆ T) (hl : L ⊆ J) :
    tile D S L ≤ tile D T J :=
  (weight_mono (stripe_nn hd _) hs).trans (sum_le_sum fun _ _ => stripe_mono hd hl _)
lemma tile_le (hd : nn D) (S T : Finset X) : tile D S T ≤ wt D :=
  tile_mono hd (subset_univ _) (subset_univ _)
lemma tile_front_le (hd : nn D) (A : Board X X) (S T : Finset X) :
    tile (front A D) S T ≤ tile D S T := sum_le_sum fun _ _ => stripe_front_le hd _ _ _
lemma tile_add (D E : Wt X) (S T : Finset X) :
    tile (D+E) S T = tile D S T + tile E S T := by simp [tile,stripe_add,sum_add_distrib]
lemma tile_sub (D E : Wt X) (S T : Finset X) :
    tile (D-E) S T = tile D S T - tile E S T := by simp [tile,stripe_sub,sum_sub_distrib]
lemma tile_cut (D : Wt X) (S T : Finset X) :
    tile D (univ \ S) T + tile D S T = tile D univ T := sum_sdiff (subset_univ _)
lemma tile_split (D : Wt X) (S T : Finset X) :
    tile D S (univ \ T) + tile D S T = ∑ i ∈ S, row D i := by
  rw [tile,tile,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => stripe_cut _ _ _
lemma wt_partition (hd : Sym D) (S : Finset X) :
    wt D = tile D (univ \ S) (univ \ S) + 2*tile D S (univ \ S) + tile D S S := by
  have h := tile_split D univ S
  rw [← tile_cut D S (univ \ S),← tile_cut D S S,tile_flip hd (univ \ S) S] at h
  change _ = wt D at h
  linarith only [h]

lemma wt_add (D E : Wt X) : wt (D+E) = wt D + wt E := by simp [wt,row_add,sum_add_distrib]


def back (A : Board X X) (D : Wt X) := D - front A D

lemma back_nn (A : Board X X) (h : nn D) : nn (back A D) := fun i j =>
  sub_nonneg.mpr (front_le A h i j)
lemma back_le (A : Board X X) (h : nn D) (i j : X) : back A D i j ≤ D i j :=
  sub_le_self _ (front_nn A h i j)
lemma back_sub (A : Board X X) (D : Wt X) (S T : Finset X) :
    tile (back A D) S T = tile D S T - tile (front A D) S T := tile_sub _ _ _ _
lemma back_off (h : j ∉ A i) (D : Wt X) : back A D i j = D i j := by
  rw [back,Pi.sub_apply,Pi.sub_apply,front_off h,sub_zero]
lemma back_add (A : Board X X) (D E : Wt X) : back A (D+E) = back A D + back A E := by
  rw [back,front_add,back,back]; abel
lemma tile_loss (hd : nn D) (hl : S ⊆ T) (J : Finset X) :
    tile D S univ ≤ tile (front A D) S (univ \ J) + tile (back A D) T (univ \ J) + tile D T J := by
  have hh := tile_split D S J
  change _ = tile D S univ at hh
  have he := tile_mono (back_nn A hd) hl (Subset.refl (univ \ J))
  rw [back_sub,back_sub] at he
  rw [back_sub]
  linarith only [hh,he,tile_mono hd hl (Subset.refl J)]

lemma size_cut (S : Finset X) : (#(univ \ S):ℤ) + #S = Fintype.card X := by
  have h := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at h; omega

end Full

end
end HMY
