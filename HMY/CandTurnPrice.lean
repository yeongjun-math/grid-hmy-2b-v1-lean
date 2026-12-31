module

public import HMY.CandUniqueCenter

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


lemma turn_price (g : Plain A) (i : X) :
    tile (R A) (A i) (A i) = row (turns A univ) i := by
  have h (a : X) (ha : a ∈ A i) (b : X) (hb : b ∈ A i) :
      R A a b = through A {i} (univ \ {i}) a b := by
    by_cases e : a=b
    · subst b; simp [through,meetOff]
    have ht : meetOff A {i} a b = 1 := by
      simp [meetOff,meetOn,e,inter_singleton_of_mem (mem_inter.mpr ⟨g.flip ha,g.flip hb⟩)]
    have h₀ := meetOff_cut A {i} a b
    have hn := meetOff_nn A (univ \ {i}) a b
    rw [through,repeat_off,ht,one_mul]
    omega
  have ht : tile (R A) (A i) (A i) = tile (through A {i} (univ \ {i})) (A i) (A i) :=
    sum_congr rfl fun a ha => sum_congr rfl (h a ha)
  have hs : seals A (A i) {i} := by intro a ha; rw [mem_singleton.mp ha]
  have h₁ (j : X) : turns A (A i) i j = turns A univ i j :=
    hs.keep (mem_singleton_self i) j
  rw [ht,through_switch g _ disjoint_sdiff_self_right]
  have h₂ := stripe_cut (turns A univ) {i} i
  have h₃ : stripe (turns A univ) {i} i = 0 := by simp [stripe,turns,meetOff,pairs]
  rw [h₃,add_zero] at h₂
  simp only [tile,sum_singleton,stripe,h₁]
  exact h₂

namespace Framed
variable (p : Framed q A S J)
include p

lemma neighbors_lost (L : Finset X) :
    tile (meetOn A J) J L ≤ 102*q*(#J:ℤ)^2 := by
  rw [meetOn_identity p.plain]
  have h (i : X) (_ : i ∈ J) : touch A J i * touch A L i ≤ (#J:ℤ)*(102*q) :=
    mul_le_mul (Int.ofNat_le.mpr (card_le_card inter_subset_right))
      ((Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans (p.deg_bound i))
      (touch_nn A L i) (Int.natCast_nonneg _)
  linarith only [isum_hi h]

lemma single_center_budget :
    2*q*(∑ i ∈ J, negW q A i) ≤ tile (turns A (univ \ J)) J (univ \ J) +
      408*q*(#J:ℤ)^2 + 404*q*(#J:ℤ) := by
  have he := sum_le_sum (s:=J) fun i _ => p.many_repeat i
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  have hh := tile_split (R A) J J
  change _ = ∑ i ∈ J, errors A i at hh
  linarith only [he,hh,p.small_inside,minimum_turns A J (univ \ J),p.neighbors_lost (univ \ J)]

lemma erase_centers (b : Plain B) (h : Enlarge B A)
    (hc : ∀ i ∈ J, tile (R A) (B i) (B i) ≤ 300001*e*q) :
    (#(squares B):ℤ) + 8*q*(∑ i ∈ J, negW q A i) ≤ (#(squares A):ℤ) +
      1632*q*(#J:ℤ)^2 + 1616*q*(#J:ℤ) + 1200004*e*q*(#J:ℤ) := by
  have hl (i : X) (hi : i ∈ J) : row (turns B univ) i ≤ 300001*e*q := by
    rw [← turn_price b]
    exact (sub_tile (sub_repeat h) (B i) (B i)).trans (hc i hi)
  linarith only [isum_hi hl,p.single_center_budget,unique_erased p.plain b h J,
    turn_cap B (univ \ J) J]

end Framed

end Full

end
end HMY
