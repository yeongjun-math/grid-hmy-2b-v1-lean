module

public import HMY.CandHead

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

namespace Protected
variable (p : Protected q A S)
include p

lemma shielded {u : ℤ} (hu : 1 ≤ u) :
    Framed q A (hold A S (centers q A u)) (centers q A u) :=
  ⟨p.widen subset_union_left,((p.centers_in hu).trans p.reg).trans subset_union_left,
    seal_hold _ _ _⟩

lemma tail_tiny {u z : ℤ} (hz : 1 ≤ z) (hr : 10^6 ≤ r) (hs : (#S:ℤ) ≤ r*q)
    (hu : 1000*r^2*z^2 ≤ u) (ht : ∀ i ∈ T, i ∉ centers q A u) :
    z * (∑ i ∈ T, negW q A i * reserve q A S i) ≤ q^2 := by
  have h := sum_mul_sq_le_sq_mul_sq T (negW q A) (reserve q A S)
  have ha := keep_small ht p.pos p.neg_max
  have hb := (weight_total (fun i => sq_nonneg (reserve q A S i)) T).trans (p.reserve_norm S hr hs)
  have hp := p.pos
  have hrp : 0 < r := by omega
  have hzp : 0 < z := by omega
  have hn := mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
    (show 0 ≤ 100*q^2 by positivity)
  have hh := (mul_le_mul_of_nonneg_left h (show 0 ≤ 1000*r^2*z^2 by positivity))
  apply cs_root (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ (show 0 < 1000*r^2 by positivity)).mp
  have hm := mul_le_mul_of_nonneg_right hu (sum_nonneg (s:=T) (f:=fun i => (negW q A i)^2)
    fun _ _ => sq_nonneg _)
  have ho := mul_le_mul_of_nonneg_right hm (sum_nonneg (s:=T)
    (f:=fun i => (reserve q A S i)^2) fun _ _ => sq_nonneg _)
  linarith only [hh,hn,ho]

lemma tail_cut {u v z : ℤ} (hz : 1 ≤ z) (hr : 10^6 ≤ r) (hs : (#S:ℤ) ≤ r*q)
    (hu : u ≤ v) (hv : 1000*r^2*z^2 ≤ v) :
    z * debt q A S (centers q A u) ≤
      q^2 + z*(q+1)*(gainMass q A v - gainMass q A u) := by
  let J := centers q A u
  let I := centers q A v
  let T := S \ J
  let f₀ := fun i => negW q A i * reserve q A S i
  have hh := p.tail_tiny (u:=v) (T:=T \ I) hz hr hs hv
    (fun _ hi => (mem_sdiff.mp hi).2)
  have hi : ∑ i ∈ T ∩ I, f₀ i ≤ (q+1) * ∑ i ∈ I \ J, negW q A i := by
    have h : T ∩ I ⊆ I \ J := by
      intro i hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp hi).2,(mem_sdiff.mp (mem_inter.mp hi).1).2⟩
    have he (i : X) (_ : i ∈ T ∩ I) : f₀ i ≤ negW q A i * (q+1) :=
      mul_le_mul_of_nonneg_left (reserve_le q A S i) (neg_nn q A i)
    apply (sum_le_sum he).trans
    rw [← sum_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (weight_mono (neg_nn q A) h) (by have := p.pos; omega)
  have hx : ∑ i ∈ I \ J, negW q A i = gainMass q A v - gainMass q A u :=
    eq_sub_of_add_eq (sum_sdiff (center_inc hu))
  rw [hx] at hi
  have ht : (∑ i ∈ T \ I, f₀ i) + (∑ i ∈ T ∩ I, f₀ i) =
      debt q A S (centers q A u) := by
    rw [add_comm]
    exact sum_inter_add_sum_sdiff T I f₀
  change z * (∑ i ∈ T \ I, f₀ i) ≤ q^2 at hh
  linarith only [hh,congrArg (fun a : ℤ => z*a) ht,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ z by omega)]

end Protected

end Full

end
end HMY
