module

public import HMY.ExtraFlip

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace OneExtra
variable (p : OneExtra q B) {i j x y z : X}
lemma loop_second_any (hB : Free B) (hs : dual B = B) :
    ∑ i, ((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ) =
      (#(loops B):ℤ)*(#(loops B)-1) - ∑ x ∈ loops B, (#(miss B x ∩ loops B):ℤ) := by
  have he (x : X) (hx : x ∈ loops B) :
      load B (fun i => (loopNbr B i:ℤ)-1) x =
        (#(loops B):ℤ)-1-#(miss B x ∩ loops B) := by
    have ht := sum_miss hB x (loops B)
    simp only [ite_eq_left hx,hs,inter_comm (B _) (loops B)] at ht
    rw [load,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold loopNbr
    linarith
  have h := sum_congr (s₁:=loops B) rfl he
  rw [load_sum,hs,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  simp only [inter_comm (B _) (loops B)] at h
  exact h


include p
lemma second :
    ∑ i, ((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ) =
      (#(loops B):ℤ)*(#(loops B)-2) := by
  have hh (x : X) (hx : x ∈ loops B) : (#(miss B x ∩ loops B):ℤ) = 1 := by
    rw [inter_eq_left.mpr (show miss B x ⊆ loops B from fun _ h => p.partner_loop h hx),p.single]
    rfl
  rw [loop_second_any p.free p.sym,sum_congr rfl hh,sum_const,nsmul_eq_mul]
  ring

lemma pair_excess :
    2 * ∑ i, ((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ) ≤
      ((q+1)*(#(loops B):ℤ) - Fintype.card X + #(unseen B))*(#(loops B):ℤ) := by
  have he (i : X) (_ : i ∈ univ) :
      2*(((loopNbr B i:ℤ)-1)*(loopNbr B i:ℤ)) ≤
        ((loopNbr B i:ℤ)-1 + if i ∈ unseen B then (1:ℤ) else 0)*(#(loops B):ℤ) := by
    by_cases hi : i ∈ unseen B
    · simp only [ite_eq_left hi,mem_unseen.mp hi,Nat.cast_zero]
      ring_nf
      exact le_rfl
    rw [ite_eq_right hi,add_zero]
    rw [mem_unseen] at hi
    linarith only [mul_le_mul_of_nonneg_left (p.half i) (show 0 ≤ (loopNbr B i:ℤ)-1 by omega)]
  have ht := sum_le_sum he
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_sub_distrib,loop_total p.reg,
    sum_const,nsmul_eq_mul,card_univ,mul_one,sum_boole,filter_mem_eq_inter,univ_inter] at ht
  exact ht

lemma many_loops (hq : 6 ≤ q)
    (hr : (#(loops B):ℤ) + #(loops (twist B)) = 2*(q+1)) :
    q+1 < (#(loops B):ℤ) := by
  have hz : (#(unseen B):ℤ) ≤ #(loops (twist B)) := Int.ofNat_le.mpr (card_le_card p.zeros)
  have hh := p.pair_excess
  rw [p.second,p.size,mul_comm (#(loops B):ℤ) ((#(loops B):ℤ)-2),← mul_assoc] at hh
  have hb : 0 < (#(loops B):ℤ) := by have := p.loop_bound (by omega); omega
  have ht := (mul_le_mul_iff_left₀ hb).mp hh
  obtain ⟨m,hm⟩ := p.paired
  obtain ⟨l,hl⟩ := p.even
  by_contra! hn
  have hu := mul_le_mul_of_nonneg_left (show (#(loops B):ℤ) ≤ q by omega)
    (show 0 ≤ q-2 by omega)
  linarith only [hu,hr,ht,hq,hz]

end OneExtra

end
end HMY
