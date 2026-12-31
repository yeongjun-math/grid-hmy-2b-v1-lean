module

public import HMY.RegularMatrix

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

def loops (B : Board X X) := univ.filter (fun i => i ∈ B i)
def loopNbr (B : Board X X) (i : X) : ℕ := #(loops B ∩ B i)

variable {B : Board X X} {q : ℤ}

@[simp] lemma mem_loops {i : X} : i ∈ loops B ↔ i ∈ B i := by simp [loops]

lemma symm_mem (hs : dual B = B) {i j : X} : i ∈ B j ↔ j ∈ B i := by
  conv_lhs => rw [← hs]
  exact mem_dual

lemma loop_total (hr : Regular q B) :
    ∑ i, (loopNbr B i : ℤ) = (q+1) * (#(loops B) : ℤ) := by
  have hc (i : X) : (loopNbr B i : ℤ) = ∑ j ∈ loops B, if i ∈ dual B j then (1:ℤ) else 0 := by
    rw [loopNbr,inter_comm,card_inter_sum]
    simp
  simp_rw [hc]
  rw [sum_comm]
  have he (j : X) : (∑ i, if i ∈ dual B j then (1:ℤ) else 0) = q+1 := by
    have h := hr.2 j
    unfold f dual at h
    simp
    omega
  simp_rw [he]
  rw [sum_const,nsmul_eq_mul,mul_comm]

/-- The handshaking lemma within a set on which no loop occurs. -/
lemma degree_even_on (hs : dual B = B) (S : Finset X) (hl : ∀ i ∈ S, i ∉ B i) :
    ∃ m : ℤ, (∑ x ∈ S, (#(S ∩ B x) : ℤ)) = 2*m := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    have hn := hl i (mem_insert_self i S)
    obtain ⟨m,hm⟩ := ih fun j hj => hl j (mem_insert_of_mem hj)
    have step (x : X) :
        (#(insert i S ∩ B x) : ℤ) =
          (#(S ∩ B x) : ℤ) + if x ∈ B i then (1:ℤ) else 0 := by
      rw [inter_comm (insert i S),card_inter_sum,sum_insert hi,inter_comm S,card_inter_sum]
      simp only [symm_mem hs (i:=i) (j:=x)]
      rw [add_comm]
    refine ⟨m+#(B i ∩ S),?_⟩
    rw [sum_insert hi]
    simp_rw [step]
    rw [sum_add_distrib,hm,← card_inter_sum,inter_comm S,ite_eq_right hn]
    ring

lemma zero_loop_nbr (hz : loopNbr B i = 0) {x : X} (hx : x ∈ B i) : x ∉ B x := by
  intro hm
  have h : 0 < loopNbr B i := card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_loops.mpr hm,hx⟩⟩
  omega

lemma nonloop_change (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : 2 ∣ q) {i a b : X} (hd : miss B i = {a,b}) (hne : a ≠ b)
    (hz : loopNbr B i = 0) :
    (adj B i a = 1 ∧ adj B i b = 0) ∨ (adj B i a = 0 ∧ adj B i b = 1) := by
  have hnii : i ∉ B i := by
    intro h
    exact zero_loop_nbr hz h h
  obtain ⟨m,hm⟩ := degree_even_on hs (B i) (fun _ h => zero_loop_nbr hz h)
  have hdg := hr.1 i
  unfold f at hdg
  have ht := sum_miss hB i (B i)
  rw [← sum_meet,hm,ite_eq_right hnii,hd,inter_comm,card_inter_sum,
      sum_insert (by simp [hne]),sum_singleton] at ht
  obtain ⟨l,hl⟩ := hq
  by_cases ha : a ∈ B i <;> by_cases hb : b ∈ B i <;>
    simp [ha,hb] at ht ⊢ <;> omega

lemma nbr_total_q (hr : Regular q B) :
    ∑ i, (loopNbr B i : ℚ) = ((q:ℚ)+1) * (#(loops B) : ℚ) := by
  exact_mod_cast loop_total hr

end
end HMY
