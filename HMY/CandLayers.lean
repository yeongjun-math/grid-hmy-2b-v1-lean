module

public import HMY.CandBlock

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

namespace Holes
variable (p : Holes q A S)
include p

lemma level_step (h : J ⊆ S) (hi : i ∈ univ \ S) : stripe (U A) J i + 1 ≤
    stripe (U A) S i + stripe (R A) S i + ind (alone A S) i +
      ind (blocked A S J) i + touch A J i := by
  have he := stripe_mono (U_nn A) h i
  have h₁ := stripe_nn (R_nn A) S i
  have h₂ := ind_nn (alone A S) i
  have h₃ := ind_nn (blocked A S J) i
  have h₄ := touch_nn A J i
  by_cases hi₁ : i ∈ alone A S
  · have : ind (alone A S) i = 1 := by simp [ind,hi₁]
    omega
  have hr : stripe (R A) (univ \ S) i = 1 := by
    have hn : stripe (R A) (univ \ S) i ≠ 0 := fun hz => hi₁ (mem_filter.mpr ⟨hi,hz⟩)
    have hl : stripe (R A) (univ \ S) i ≤ 1 := p.thin i hi
    have := stripe_nn (R_nn A) (univ \ S) i
    omega
  by_contra! hn
  have hm : row (R A) i = 1 := by have := stripe_cut (R A) S i; omega
  have hu : mate A i ∈ univ \ S := by
    rw [single_val (R_nn A) hm,ind] at hr
    split at hr
    · assumption
    omega
  have hv (j : X) (hj : 0 < U A i j) : j ∈ J := by
    have hs : j ∈ S := by
      by_contra hb
      exact hj.ne' (p.clear i hi j (mem_sdiff.mpr ⟨mem_univ _,hb⟩))
    by_contra hl
    have hg := stripe_single (U_nn A) (show j ∈ S \ J from mem_sdiff.mpr ⟨hs,hl⟩) i
    have ht : stripe (U A) (S \ J) i + stripe (U A) J i = stripe (U A) S i :=
      sum_sdiff h
    omega
  have hh : i ∈ blocked A S J := mem_filter.mpr ⟨hi,hm,hu,hv,by omega⟩
  have : ind (blocked A S J) i = 1 := by simp [ind,hh]
  omega

lemma level_bound (h : J ⊆ S) (hn : Root q n) :
    tile (U A) (univ \ S) J ≤ tile (U A) (univ \ S) S - (#(univ \ S):ℤ) +
      tile (R A) (univ \ S) S + #(alone A S) + q*(n+2) + (q+1)*(#J:ℤ) := by
  have he := sum_le_sum (s:=univ \ S) fun i hi => p.level_step h hi
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at he
  have hx := weight_total (ind_nn (alone A S)) (univ \ S)
  have hy := weight_total (ind_nn (blocked A S J)) (univ \ S)
  rw [sum_ind] at hx hy
  have hz : ∑ i ∈ univ \ S, touch A J i ≤ (#J:ℤ)*(q+1) := by
    rw [restrict_linear p.plain]
    exact isum_hi (fun i _ => p.partial_inc i)
  unfold tile
  linarith only [he,hx,hy,hz,p.blocked_bound J hn]

lemma short_balance :
    (#(univ \ S):ℤ) - #(alone A S) ≤ tile (R A) (univ \ S) (univ \ S) := by
  have he (i : X) (hi : i ∈ univ \ S) :
      1 ≤ stripe (R A) (univ \ S) i + ind (alone A S) i := by
    have ht := stripe_nn (R_nn A) (univ \ S) i
    simp only [ind,alone,mem_filter,hi,true_and]
    split <;> omega
  have h := isum_lo he
  rw [mul_one,sum_add_distrib,← tile] at h
  have ht := weight_total (ind_nn (alone A S)) (univ \ S)
  rw [sum_ind] at ht
  omega

lemma holes_caps :
    2*tile (U A) (univ \ S) S + tile (U A) S S ≤ 2*q^2+8*q := by
  rw [← p.holes_part]
  have ht := p.simple_budget
  have hh : 0 ≤ ∑ i, (f q A i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold wt
  simp_rw [hole_row]; omega

lemma bottom :
    2*tile (R A) (univ \ S) S + tile (U A) S S ≤
      2*surplus q A S + 2*(#(alone A S):ℤ) + 2*(#S:ℤ) + 8*q := by
  linarith only [p.holes_caps,p.balance_out,p.short_balance,p.low,size_cut S,p.order,p.pos,
    mul_le_mul_of_nonneg_left p.low p.pos.le]

lemma top : tile (U A) (univ \ S) S ≤ (#(univ \ S):ℤ) + #S + 4*q := by
  linarith only [p.holes_caps,size_cut S,p.order,p.pos,tile_nn (U_nn A) S S]

end Holes

end Full

end
end HMY
