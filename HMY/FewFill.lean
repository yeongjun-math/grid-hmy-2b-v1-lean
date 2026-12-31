module

public import HMY.FewLink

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

namespace Few
variable (p : Few q e A)
include p


lemma enlarge : Enlarge A (patched q A) := fun _ => subset_union_left

lemma fewer (i : X) : miss (patched q A) i ⊆ miss A i := by
  intro j hj
  obtain ⟨hne,hc⟩ := mem_miss.mp hj
  apply mem_miss.mpr
  refine ⟨hne,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro t ht
  have h := inter_subset_inter (p.enlarge i) (p.enlarge j) ht
  rw [hc] at h
  exact notMem_empty _ h

lemma fill (hj : j ∈ link q A i) :
    A j ∩ miss A i ⊆ miss A i \ miss (patched q A) i := by
  intro x hx
  obtain ⟨ha,hm⟩ := mem_inter.mp hx
  refine mem_sdiff.mpr ⟨hm,?_⟩
  intro hc
  have h₁ : j ∈ patched q A i := mem_union_right _ hj
  have h := mem_inter.mpr ⟨h₁,p.enlarge x (p.swap ha)⟩
  rw [(mem_miss.mp hc).2] at h
  exact notMem_empty _ h

lemma after (i : X) : errors (patched q A) i ≤ 2000*e := by
  let C := patched q A
  have he := p.base
  have ht := overlap_in (a:=q+1-600*e) (b:=4*e) (fun j => A j ∩ miss A i) (link q A i)
    (miss A i \ miss C i) (by omega)
    (fun j h => p.high (p.connects h).1 (p.connects h).2.2.1)
    (fun _ h => p.fill h) (by
      intro x _ y _ h
      exact le_trans (Int.ofNat_le.mpr (card_le_card (inter_subset_inter
        inter_subset_left inter_subset_left))) (p.pair_bound h))
  have h₁ := p.miss_size i
  have h₂ := p.card_le i
  have h₃ := p.exact i
  have h₄ : ((#(link q A i):ℤ))^2 ≤ 9 := by
    nlinarith only [mul_self_le_mul_self (Int.natCast_nonneg _) h₂]
  have hs : miss C i ⊆ miss A i := p.fewer i
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at ht
  rw [← p.reg.same,hole_row]
  change (#(miss C i):ℤ) ≤ _
  rw [← h₃] at h₁
  linarith only [ht,h₁.2,he,Int.natCast_nonneg (#(link q A i)),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ e by omega),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ e by omega)]

lemma R_mono (i j : X) : R A i j ≤ R (patched q A) i j := by
  have h := card_le_card (inter_subset_inter (p.enlarge i) (p.enlarge j))
  unfold R
  split <;> omega

lemma old_R (hi : i ∉ defects q A) (hj : j ∉ defects q A) :
    R (patched q A) i j = R A i j := by
  rw [R,p.old hi,p.old hj]
  rfl

lemma mono (i : X) : errors A i ≤ errors (patched q A) i :=
  sum_le_sum (fun j _ => p.R_mono i j)

lemma added : ∑ i, (errors (patched q A) i - errors A i) ≤ 12000*e := by
  let C := patched q A
  let P := defects q A
  let v := fun i j => if i ∈ P then R C i j else 0
  have h (i j : X) : R C i j - R A i j ≤ v i j + v j i := by
    have := R_nn A i j
    have := R_nn C i j
    have := flip_R C i j
    unfold v
    split
    · split <;> omega
    next hi =>
      split
      · omega
      next hj => rw [show R C i j = R A i j from p.old_R hi hj]; omega
  have ha : (∑ i, ∑ j, v i j) ≤ 6000*e := by
    have hh := isum_hi (s:=P) (fun i _ => p.after i)
    have h₁ : (#P:ℤ) ≤ 3 := p.few
    have he := p.base
    have hv (i : X) : (∑ j, v i j) = if i ∈ P then errors C i else 0 := by
      by_cases hi : i ∈ P <;> simp [v,hi,errors]
    simp_rw [hv]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    unfold C
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ e by omega)]
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp_rw [sum_sub_distrib,sum_add_distrib] at hh
  rw [sum_comm (f:=fun i j => v j i)] at hh
  rw [sum_sub_distrib]
  change (∑ i, errors C i) - (∑ i, errors A i) ≤ _
  unfold errors
  linarith only [hh,ha]

end Few
end Full

end
end HMY
