module

public import HMY.Graphs
public import HMY.Transitions

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def unseen (B : Board X X) : Finset X := univ.filter fun i => loopNbr B i = 0
@[simp] lemma mem_unseen {i : X} : i ∈ unseen B ↔ loopNbr B i = 0 := by simp [unseen]

lemma inter_swap (B : Board X X) (hs : dual B = B) (S T : Finset X) :
    ∑ i ∈ S, (#(B i ∩ T):ℤ) = ∑ j ∈ T, (#(B j ∩ S):ℤ) := by
  simp_rw [card_inter_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [symm_mem hs (i:=i) (j:=j)]

/-- The missing pairs on one extra label form a perfect matching.
Parity makes every row with no looped neighbor see its partner.
Those rows cannot see each other across different pairs. -/
structure OneExtra (q : ℤ) (B : Board X X) : Prop where
  even : 2 ∣ q
  size : (Fintype.card X:ℤ) = q^2+q+1+1
  free : Free B
  sym : dual B = B
  reg : Regular q B

namespace OneExtra
variable (p : OneExtra q B) {i j x y : X}
include p
lemma single (i : X) : #(miss B i) = 1 := by
  have := regular_miss p.free p.reg p.size i
  omega

lemma partner (hi : i ∈ unseen B) : ∃ x ∈ miss B i, x ∈ B i := by
  have hz := mem_unseen.mp hi
  have hn : i ∉ B i := fun h => zero_loop_nbr hz h h
  obtain ⟨m,hm⟩ := degree_even_on p.sym (B i) (fun _ h => zero_loop_nbr hz h)
  have ht := sum_miss p.free i (B i)
  rw [← sum_meet,hm,ite_eq_right hn] at ht
  have hd := p.reg.1 i
  unfold f at hd
  obtain ⟨k,hk⟩ := p.even
  have he : 0 < #(miss B i ∩ B i) := by omega
  obtain ⟨x,hx⟩ := card_pos.mp he
  exact ⟨x,mem_inter.mp hx⟩

lemma single_of (hx : x ∈ miss B i) : miss B i = {x} := by
  obtain ⟨u,hu⟩ := card_eq_one.mp (p.single i)
  rw [hu] at hx ⊢
  rw [mem_singleton.mp hx]

lemma opposite (hx : x ∈ miss B i) (hy : y ∈ miss B j) (hij : j ∈ B i) : y ∈ B x := by
  have h : (adj B * adj (miss B)) i y = (adj (miss B) * adj B) i y := by
    rw [regular_commute p.free p.sym p.reg]
  rw [adj_right,adj_left,miss_symmetric,p.single_of hx,p.single_of (miss_comm.mp hy),
    sum_singleton,sum_singleton] at h
  by_contra hn
  simp [hij,hn] at h

lemma internal (hi : i ∈ unseen B) : #(B i ∩ unseen B) ≤ 1 := by
  refine le_trans (card_le_card (t := miss B i) ?_) (p.single i).le
  intro j hj
  obtain ⟨hij,hj⟩ := mem_inter.mp hj
  obtain ⟨x,hx,hxi⟩ := p.partner hi
  obtain ⟨y,hy,hyj⟩ := p.partner hj
  have he := p.opposite hx hy hij
  by_contra hn
  have hn' : i ≠ y := by rintro rfl; exact hn (miss_comm.mp hy)
  have hxy : j=x := card_le_one.mp (p.free i y hn') _
    (mem_inter.mpr ⟨hij,(symm_mem p.sym).mp hyj⟩) _
    (mem_inter.mpr ⟨hxi,(symm_mem p.sym).mp he⟩)
  exact hn (hxy.symm ▸ hx)

/-- Counting incidences across the cut gives a bound without a
nonsquare hypothesis. -/
theorem cut (hq : 0 ≤ q) :
    (Fintype.card X:ℤ)*q ≤ (2*q+1)*(q+1)*(#(loops B):ℤ) := by
  let U := unseen B
  let V := univ \ U
  have h0 : ∀ i, (#(B i):ℤ) = q+1 := fun i => by
    have hh := p.reg.1 i
    unfold f at hh
    omega
  have hv : (#V:ℤ) ≤ (q+1)*(#(loops B):ℤ) := by
    have hh (i : X) (hi : i ∈ V) : (1:ℤ) ≤ loopNbr B i := by
      have ht : loopNbr B i ≠ 0 := fun h => (mem_sdiff.mp hi).2 (mem_unseen.mpr h)
      omega
    have ht := cost_of_set (fun i => Int.natCast_nonneg (loopNbr B i)) hh
    rwa [loop_total p.reg,mul_one] at ht
  have hu (i : X) (hi : i ∈ U) : q ≤ (#(B i ∩ V):ℤ) := by
    have hs : B i ∩ V = B i \ U := by ext; simp [V]
    rw [hs]
    have hh := card_sdiff_add_card_inter (B i) U
    have hh' : #(B i ∩ U) ≤ 1 := p.internal hi
    have := h0 i
    omega
  have h₁ := isum_lo hu
  rw [inter_swap B p.sym U V] at h₁
  have h₂ := isum_hi (s:=V) (w:=fun i => (#(B i ∩ U):ℤ)) (a:=q+1)
    fun i _ => (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (h0 i).le
  have hs : (#U:ℤ) + #V = Fintype.card X := by
    have ht := card_sdiff_add_card_inter univ U
    rw [univ_inter,card_univ] at ht
    unfold V
    omega
  linarith only [h₁,h₂,congrArg (fun z : ℤ => z*q) hs,
     mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*q+1 by omega)]

theorem loop_bound (hq : 1 ≤ q) : q < 3*(#(loops B):ℤ) := by
  have ht := p.cut (by omega)
  rw [p.size] at ht
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2*q+1)*(q+1))
  linarith only [ht,hh,pow_pos (show 0 < q by omega) 3,hq]

end OneExtra

end
end HMY
