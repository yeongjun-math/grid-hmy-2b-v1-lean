module

public import HMY.CandBudgets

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

lemma narrow_row (g : Plain A) (h : uniqueOn A (univ \ S)) (j : X) :
    stripe (front A (R A)) (univ \ S) j ≤ touch A S j := by
  let L := univ \ S
  have he (i : X) (hi : i ∈ A j ∩ L) : R A j i ≤ touch A (A j ∩ S) i := by
    have hn := (g.ne (mem_inter.mp hi).1).symm
    have hh := h.meet g j i
    rw [repeat_off,← meetOff_cut A S]
    have hc : meetOff A S j i = touch A (A j ∩ S) i := by
      rw [meetOff,ite_eq_right hn,meetOn,touch,inter_comm (A j),inter_assoc]
    have := touch_nn A (A j ∩ S) i
    omega
  have hh (i : X) (hi : i ∈ A j ∩ S) : touch A (A j ∩ L) i ≤ 1 := by
    have hn := g.ne (mem_inter.mp hi).1
    rw [touch,← inter_assoc]
    simpa only [meetOff,ite_eq_right hn,meetOn] using h.meet g i j
  rw [stripe_front]
  apply (sum_le_sum he).trans
  rw [restrict_linear g]
  have hu := isum_hi hh
  simpa [touch] using hu

lemma narrow (g : Plain A) (h : uniqueOn A (univ \ S)) :
    tile (front A (R A)) (univ \ S) univ ≤ tile (line A) S S := by
  have h₀ : tile (front A (R A)) (univ \ S) (univ \ S) ≤ 0 :=
    (tile_front_le (R_nn A) _ _ _).trans (le_of_eq h.zero)
  have h₁ : tile (front A (R A)) S (univ \ S) ≤ tile (line A) S S := by
    apply sum_le_sum; intro i _
    rw [stripe_line]
    exact narrow_row g h i
  have hh := tile_cut (front A (R A)) S (univ \ S)
  rw [tile_flip (front_sym g (R_sym A)) univ (univ \ S)] at hh
  omega

lemma odd_trouble (g : Plain A) (he : 2 ∣ q) (hi : f q A i = 0) :
    1 ≤ stripe (front A (U A)) univ i + stripe (front A (R A)) univ i := by
  by_contra! hn
  have hu := stripe_nn (front_nn A (U_nn A)) univ i
  have hr := stripe_nn (front_nn A (R_nn A)) univ i
  have hh (j : X) (hj : j ∈ A i) : (#(A i ∩ A j):ℤ) = 1 := by
    have h₁ := stripe_single (front_nn A (U_nn A)) (mem_univ j) i
    have h₂ := stripe_single (front_nn A (R_nn A)) (mem_univ j) i
    rw [front_on hj] at h₁ h₂
    rw [line_code,ite_eq_right (g.ne hj).symm]
    have := R_nn A i j
    have := U_nn A i j
    omega
  obtain ⟨m,hm⟩ := degree_even_on g.sym (A i) (fun j _ => g.diag j)
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,deg_f q A i,hi,mul_one] at hm
  omega

lemma outside_blast (g : Plain A) (he : 2 ∣ q) (hs : defects q A ⊆ S)
    (h : uniqueOn A (univ \ S)) :
    (#(univ \ S):ℤ) + blast A S ≤ tile (U A) (univ \ S) univ + tile (line A) S S ∧
    tile (back A (U A)) (univ \ S) univ ≤ blast A S + tile (line A) S S := by
  let L := univ \ S
  have ho (i : X) (hi : i ∈ L) := odd_trouble g he (gap_on hs hi)
  have hb (i : X) (hi : i ∈ L) : 1+max (row (U A) i - 1) 0 ≤
      row (U A) i + stripe (front A (R A)) univ i := by
    have := ho i hi
    have : stripe (front A (U A)) univ i ≤ row (U A) i := stripe_front_le (U_nn A) _ _ _
    have := stripe_nn (front_nn A (R_nn A)) univ i
    omega
  have hc := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hc
  change (#L:ℤ) + blast A S ≤ tile (U A) L univ + tile (front A (R A)) L univ at hc
  refine ⟨hc.trans (add_le_add_right (narrow g h) _),?_⟩
  have h₀ := isum_lo ho
  rw [sum_add_distrib,mul_one] at h₀
  have h₁ := sum_le_sum (s:=L) fun i _ => le_max_left (row (U A) i - 1) (0:ℤ)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h₁
  change (#L:ℤ) ≤ tile (front A (U A)) L univ + tile (front A (R A)) L univ at h₀
  change tile (U A) L univ - (#L:ℤ) ≤ blast A S at h₁
  rw [back_sub]
  unfold L at *
  linarith only [h₀,h₁,narrow g h]

end Full

end
end HMY
