module

public import HMY.CandLinks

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


lemma both_non (A : Board X X) (T : Finset X) (i j : X) :
    skip A T i j + linkDegree A T i + linkDegree A T j =
      (#T:ℤ) + ∑ v ∈ T, bit A i v * bit A j v := by
  have he (v : X) (hv : v ∈ T) :
      ind (remain A T i ∩ remain A T j) v + bit A i v + bit A j v =
        1 + bit A i v * bit A j v := by
    by_cases ha : v ∈ links A i <;> by_cases hb : v ∈ links A j <;> simp [remain,ind,bit,hv,ha,hb]
  have hs : remain A T i ∩ remain A T j ⊆ T := inter_subset_left.trans sdiff_subset
  have hh := sum_congr rfl he
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  have ht : ∑ v ∈ T, ind (remain A T i ∩ remain A T j) v = skip A T i j := by
    have ha := card_inter_sum (remain A T i ∩ remain A T j) T
    rwa [inter_eq_left.mpr hs,eq_comm] at ha
  rw [ht] at hh
  exact hh

lemma mass_degree (A : Board X X) (T : Finset X) :
    (#T:ℤ)*tile (bit A) T T ≤
      2*(∑ i ∈ T, (linkDegree A T i)^2) + mass3 A T := by
  have hh (i j : X) :
      (#T:ℤ)*bit A i j ≤ bit A i j * linkDegree A T i +
        bit A j i * linkDegree A T j + bit A i j * skip A T i j := by
    rw [bit_sym A j i]
    have ht := mul_le_mul_of_nonneg_left (show (#T:ℤ) ≤
        skip A T i j + linkDegree A T i + linkDegree A T j by
      rw [both_non]
      exact le_add_of_nonneg_right (sum_nonneg fun v _ =>
        mul_nonneg (bit_nn A i v) (bit_nn A j v))) (bit_nn A i j)
    linarith only [ht]
  have he := sum_le_sum (s:=T) fun i _ => sum_le_sum (s:=T) fun j _ => hh i j
  simp only [sum_add_distrib,← mul_sum] at he
  rw [sum_comm (s:=T) (t:=T) (f:=fun i j => bit A j i * linkDegree A T j)] at he
  simp only [← sum_mul] at he
  change (#T:ℤ)*tile (bit A) T T ≤
    (∑ i ∈ T, linkDegree A T i * linkDegree A T i) +
      (∑ i ∈ T, linkDegree A T i * linkDegree A T i) + mass3 A T at he
  simp only [sq]
  linarith only [he]

end Full

end
end HMY
