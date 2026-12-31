module

public import HMY.CandIsolated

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

def eligible (q : ℤ) (A : Board X X) (S : Finset X) (i : X) :=
  (A i ∩ club q A S).filter fun j => f q A j = 1 ∨ U A i j = 0
def incidentLoss (A : Board X X) (i j x : X) :=
  ∑ y ∈ (A x).erase i, back A (U A) j y

lemma unit_U (A : Board X X) (i j : X) : U A i j ≤ 1 := by unfold U; split <;> omega
lemma line_le (A : Board X X) (i j : X) : line A i j ≤ 1 := ind_le _ _
lemma line_on (h : j ∈ A i) : line A i j = 1 := by simp [line,ind,h]
lemma line_off (h : j ∉ A i) : line A i j = 0 := by simp [line,ind,h]

lemma U_empty (h : 0 < U A i j) : A i ∩ A j = ∅ := by
  by_cases he : j ∈ miss A i
  · exact (mem_miss.mp he).2
  simp [U,he] at h

namespace Holes
variable (p : Holes q A S)
include p

lemma hub_miss (hx : x ∈ bunch A S i) : A x ∩ A i = ∅ := by
  obtain ⟨hc,hi⟩ := mem_filter.mp hx
  rw [← hi]
  exact U_empty (by rw [hub_unit hc]; norm_num)

lemma hub_distinct (hx : x ∈ bunch A S i) (hj : j ∈ S) (ha : j ∈ A i) :
    x ∉ A j ∧ ∀ y ∈ (A x).erase i, y ∉ A j := by
  have hc := (mem_filter.mp hx).1
  have hm : x ∈ univ \ S := clean_out hc
  constructor
  · intro he
    have hv : j ∈ A x ∩ A i := mem_inter.mpr ⟨p.swap he,ha⟩
    rw [p.hub_miss hx] at hv
    exact notMem_empty _ hv
  intro y hy hh
  obtain ⟨hn,hb⟩ := mem_erase.mp hy
  have he : x ≠ j := fun e => (mem_sdiff.mp hm).2 (e.symm ▸ hj)
  have hs : ({y,i}:Finset X) ⊆ A x ∩ A j := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_inter.mpr ⟨hb,hh⟩
    exact mem_inter.mpr ⟨p.swap (p.group_adj hx),p.swap ha⟩
  have hr : 0 < R A x j := pos_R.mpr ⟨he,by simpa [hn] using card_le_card hs⟩
  have h₁ := (tidy_mate (clean_tidy hc)).1
  rw [unique_mate hc hr] at h₁
  exact (mem_sdiff.mp h₁).2 hj

lemma hub_force (hx : x ∈ bunch A S i) (hj : j ∈ S) (ha : j ∈ A i) :
    1 + f q A j - U A i j ≤ line A j (mate A x) + incidentLoss A i j x := by
  have hc := (mem_filter.mp hx).1
  have hh := p.compare hc j
  obtain ⟨hn,he⟩ := p.hub_distinct hx hj ha
  rw [(mem_filter.mp hx).2,ite_eq_right hn,line_on (p.swap ha)] at hh
  have hv : stripe (U A) (A x) j = incidentLoss A i j x + U A i j := by
    have ht := sum_erase_add (A x) (U A j) (p.swap (p.group_adj hx))
    rw [U_sym A j i] at ht
    unfold stripe incidentLoss
    exact ht.symm.trans (congrArg (fun a => a + U A i j)
      (sum_congr rfl fun y hy => (back_off (he y hy) _).symm))
  have := stripe_nn (R_nn A) (A x) j
  omega

lemma loss_weight (i j : X) :
    ∑ x ∈ bunch A S i, incidentLoss A i j x ≤ 2*row (back A (U A)) j := by
  let D := back A (U A)
  have hx (x : X) : incidentLoss A i j x = ∑ y ∈ univ.erase i,
      ind (A y) x * D j y := by
    have he (y : X) : ind (A y) x = ind (A x) y := by
      simp only [ind,p.adj (i:=x)]
    simp_rw [he]
    rw [inc_sum,show univ.erase i ∩ A x = (A x).erase i by ext; simp]
    rfl
  simp_rw [hx]
  rw [sum_comm]
  have hh (y : X) (hy : y ∈ univ.erase i) :
      ∑ x ∈ bunch A S i, ind (A y) x * D j y ≤ 2*D j y := by
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (back_nn _ (U_nn _) _ _)
    unfold ind
    rw [← card_inter_sum,inter_comm]
    exact p.group_common i (mem_erase.mp hy).1
  have ht := sum_le_sum hh
  rw [← mul_sum] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (weight_total (back_nn A (U_nn A) j) _) (by norm_num))

end Holes

end Full

end
end HMY
