module

public import HMY.CandAbnormal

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

structure Roof (q : ℤ) (A : Board X X) (Z : Finset X) : Prop where
  plain : Plain A
  big : 10^12 ≤ q
  size : 1000*(#Z:ℤ) ≤ 1001*q
  max : ∀ i, 10^5 * touch A Z i ≤ q
  few : 10^12 * wt (tax A) ≤ q^2
  meet : 1999*q^2 ≤ 1000*(∑ i ∈ Z, (touch A Z i)^2)

lemma tile_single (D : Wt X) (S : Finset X) (i : X) :
    tile D {i} S = stripe D S i := by simp [tile]

lemma tax_self (A : Board X X) (i j : X) : R A i j ≤ 1 + tax A i j := by
  unfold tax; linarith only [sq_nonneg (R A i j - 1)]

lemma stripe_simple (A : Board X X) (S : Finset X) (i : X) :
    stripe (R A) S i ≤ (#S:ℤ) + wt (tax A) := by
  have h := R_area A {i} S
  rw [tile_single,card_singleton,Nat.cast_one,one_mul] at h
  linarith only [h,tile_le (tax_nn A) {i} S]

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma bdeep : 10^60*b₀ ≤ q := by
  have h : (10^6:ℤ)^10 ≤ r^10 := pow_le_pow_left₀ (by norm_num) p.largeR _
  linarith only [p.next.late.tiny (i:=10) (by decide),mul_le_mul_of_nonneg_right h p.bp.le,
    p.bp]

lemma eps_uniform (i : X) : errors A i ≤ 4*e*q := by
  have h := stripe_cut (R A) S i
  change _ = errors A i at h
  have hh : stripe (R A) (univ \ S) i ≤ 2*e*q := by
    by_cases hi : i ∈ S
    · have hl := tile_mono (R_nn A) (singleton_subset_iff.mpr hi) (Subset.refl (univ \ S))
      rw [tile_single,tile_flip (R_sym A) S] at hl
      exact hl.trans (p.crossing p.step)
    have ht : stripe (R A) (univ \ S) i ≤ 1 := p.thin i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    linarith only [ht,p.small_e,p.pos]
  linarith only [h,hh,stripe_simple A S i,p.first_terms.2.2.2,p.smallS,p.reduce,mul_pos p.dp p.pos]

lemma z_pairs (i : X) : pairs (touch A (coreSet q A S) i) ≤ 41*b₀*q := by
  have h := p.traffic_order (coreSet q A S) {i}
  have hh := p.traffic_cap (coreSet q A S) {i}
  rw [sum_singleton,sum_singleton] at h
  rw [sum_singleton,tile_single] at hh
  change _ ≤ wt (tax A) + 2*errors A i at hh
  linarith only [h,hh,p.almost_clique,p.first_terms.2.2.2,p.eps_uniform i,p.refine_q,
    p.reduce,mul_pos p.dp p.pos,mul_pos p.ep p.pos]

lemma roof : Roof q A (coreSet q A S) := by
  have hs := p.bdeep
  have hq := mul_le_mul_of_nonneg_right hs p.pos.le
  have hd := mul_pos p.bp p.pos
  refine ⟨p.plain,p.scale.min_q,?_,?_,?_,?_⟩
  · linarith only [(abs_le.mp p.many_core).2,hs,p.bp]
  · intro i
    apply cs_root p.pos.le
    have he := p.z_pairs i
    unfold pairs at he
    have ht : touch A (coreSet q A S) i ≤ #(A i) := Int.ofNat_le.mpr (card_le_card inter_subset_left)
    linarith only [he,ht,p.deg_bound i,hq,mul_le_mul_of_nonneg_right
      (show 1 ≤ b₀ by have := p.bp; omega) p.pos.le,p.pos]
  · linarith only [hq,hd,p.first_terms.2.2.2,p.db,mul_pos p.dp p.pos]
  linarith only [hq,p.load_lb,hd]

end Refined

end Full

end
end HMY
