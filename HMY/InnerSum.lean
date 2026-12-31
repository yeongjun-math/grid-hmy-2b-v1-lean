module

public import HMY.InnerBudget

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

variable {S : Finset X} {i j u v x y : X}

lemma pair_identity (I : Finset X) (a c : X → ℤ) (s q : ℤ) :
    ∑ v ∈ I, ∑ u ∈ I, (q^2+(a v)^2+(a u)^2+s^2*c v*c u+(c v)^2*(c u)^2) =
      (#I:ℤ)^2*q^2 + 2*(#I:ℤ)*(∑ v ∈ I, (a v)^2) + s^2*(∑ v ∈ I, c v)^2 +
        (∑ v ∈ I, (c v)^2)^2 := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

lemma sum_budget {s n b c t e : ℤ} (hs : 0 ≤ s) (hn : 0 ≤ n)
    (hi : n ≤ s) (hb : b ≤ s*q^2) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hc' : c ≤ 10000*q) (he' : e ≤ t*(10000*q)) :
    n^2*q^2 + 2*n*b + s^2*c^2 + e^2 ≤ 10^9 * (s^2+t^2)*q^2 := by
  have h1 := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hn hs).mpr hi) (sq_nonneg q)
  have h2 := mul_le_mul_of_nonneg_left hb hn
  have h3 := mul_le_mul_of_nonneg_right hi (mul_nonneg hs (sq_nonneg q))
  have h4 := mul_le_mul_of_nonneg_left (sq_le_sq' (by omega) hc') (sq_nonneg s)
  have h5 := sq_le_sq' (by omega : -(t*(10000*q)) ≤ e) he'
  linarith only [h1,h2,h3,h4,h5,mul_nonneg (sq_nonneg s) (sq_nonneg q),
    mul_nonneg (sq_nonneg t) (sq_nonneg q)]

/-- The rows of S allowed to remain on a cycle. -/
structure Retained (q h m w : ℤ) (G : Board X X) (S I : Finset X) : Prop extends
    Screen q h m w G S where
  good : ∀ v ∈ I, Good q G S v
  cap : ∀ v ∈ I, |f q G v| ≤ m*w^7
  lost : (#(S \ I):ℤ) ≤ 10^20*w^5

lemma Screen.keep (a : Screen q h m w G S) : ∃ I, Retained q h m w G S I := by
  classical
  let T := S.filter (fun i => ¬Good q G S i)
  let U := S.filter (fun i => m*w^7 < |f q G i|)
  let I := S.filter (fun i => Good q G S i ∧ |f q G i| ≤ m*w^7)
  have hw := a.scale.wp; have hm := a.scale.mpos
  have ht : (#T:ℤ) ≤ 10^19 := a.good_count (filter_subset _ _) fun i hi => (mem_filter.mp hi).2
  have hu : (#U:ℤ) ≤ 10000*w^5 := by
    have hh : (#U:ℤ)*(m*w^7) ≤ 10000*q :=
      (cost_of_set (fun i => abs_nonneg (f q G i)) (fun i hi => le_of_lt
        (mem_filter.mp hi).2)).trans a.toDense.mass
    apply le_of_mul_le_mul_right _ (show 0 < m*w^7 by positivity)
    linarith only [hh,a.scale.lower]
  refine ⟨I,a,fun _ hi => (mem_filter.mp hi).2.1,fun _ hi => (mem_filter.mp hi).2.2,?_⟩
  have he : (#(S \ I):ℤ) ≤ (#T:ℤ) + #U := by
    apply cover_card
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    by_cases hi : Good q G S i
    · right
      exact mem_filter.mpr ⟨h1,lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨h1,hi,h⟩)⟩
    · exact Or.inl (mem_filter.mpr ⟨h1,hi⟩)
  have : 1 ≤ w^5 := one_le_pow₀ hw
  omega

namespace Retained
variable {I : Finset X} (a : Retained q h m w G S I)
include a

lemma sub : I ⊆ S := fun i hi => (a.good i hi).member
lemma inner_sum :
    ∑ v ∈ I, ∑ u ∈ I, (R G v u)^2 ≤ 10^53*((#S:ℤ)^2+(m*w^7)^2) := by
  have hw := a.scale.wp; have hm := a.scale.mpos
  have hc := (weight_total (fun i => abs_nonneg (f q G i)) I).trans a.toDense.mass
  have h0 : 0 ≤ ∑ i ∈ I, |f q G i| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 0 ≤ ∑ i ∈ I, |f q G i|^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he : ∑ i ∈ I, |f q G i|^2 ≤ m*w^7*(10000*q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ m*w^7))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (a.cap i hi) (abs_nonneg _)
  have hb : ∑ i ∈ I, (inner G S i)^2 ≤ (#S:ℤ)*q^2 := by
    exact ((weight_total (fun i => sq_nonneg (inner G S i)) I).trans
      (inner_square a.toPlain S)).trans (mul_le_mul_of_nonneg_left a.sqs (Int.natCast_nonneg _))
  have ht := sum_budget (Int.natCast_nonneg #S) (Int.natCast_nonneg #I)
    (Int.ofNat_le.mpr (card_le_card a.sub)) hb h0 h1 hc he
  have hh := sum_le_sum fun v hv => sum_le_sum fun u hu =>
    a.toScreen.square_pair (a.good v hv) (a.good u hu)
  simp_rw [← mul_sum] at hh
  rw [pair_identity I (inner G S) (fun i => |f q G i|) (#S:ℤ) q] at hh
  have := a.scale.qp
  apply le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
  linarith only [ht,hh]

lemma outer_sum :
    ∑ v ∈ I, outer G S v ≤ 10^23*((#S:ℤ)^2+q) := by
  have hh := sum_le_sum fun v hv => a.toScreen.outer_bound (a.good v hv)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hc := (weight_total (fun i => abs_nonneg (f q G i)) I).trans a.toDense.mass
  have hn := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (card_le_card a.sub))
    (show 0 ≤ 1+2*(#S:ℤ) by positivity)
  linarith only [hh,hc,hn,a.scale.qp,sq_nonneg ((#S:ℤ)-1),sq_nonneg (#S:ℤ)]
end Retained


end Removal

end
end HMY
