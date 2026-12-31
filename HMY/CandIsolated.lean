module

public import HMY.CandSolo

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

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma tiny_n (hn : Root q n) : (10:ℤ)^20 ≤ n := by
  have hs : (10:ℤ)^60 ≤ q := by linarith only [p.bdeep,show 1 ≤ b₀ from p.bp]
  apply cs_root (show 0 ≤ n by have := hn.pos; omega)
  linarith only [hn.low,hs]

lemma solo_mixed (hn : Root q n) :
    10^10 * (∑ i ∈ alone A (trimmed q A S), ∑ j ∈ trimmed q A S,
      R A i j * echo A S i j) ≤ n*q^2 := by
  let T := trimmed q A S
  let I := alone A T
  have hi : I ⊆ univ \ T := filter_subset _ _
  have ht := (weight_mono (w:=fun i => ∑ j ∈ T, R A i j^2)
      (fun i => sum_nonneg fun _ _ => sq_nonneg _) hi).trans p.moved_square
  have he : ∑ i ∈ I, ∑ j ∈ T, (echo A S i j)^2 ≤ 36000*q^3 := by
    rw [sum_comm]
    have h₀ := isum_hi (s:=T) fun j _ =>
      (weight_total (fun i => sq_nonneg (echo A S i j)) I).trans (p.echo_norm j)
    have hh : (#T:ℤ) ≤ 3*q := p.new_size
    linarith only [h₀,mul_le_mul_of_nonneg_right hh (sq_nonneg q)]
  have hm := (matrix_cs I T (R A) (echo A S)).trans (mul_le_mul ht he
    (sum_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (by have := p.bp; have := p.pos; positivity))
  apply cs_root (by have := hn.pos; positivity)
  change (10^10*(∑ i ∈ I, ∑ j ∈ T, R A i j * echo A S i j))^2 ≤ _
  linarith only [hm,mul_le_mul_of_nonneg_right p.bdeep (show 0 ≤ q^4 by positivity),
    mul_le_mul_of_nonneg_right hn.low (show 0 ≤ q^4 by positivity),
    show 0 ≤ b₀*q^4 by have := p.bp; positivity]

lemma few_isolated (hn : Root q n) :
    10^8 * (#(alone A (trimmed q A S)):ℤ) ≤ n*q := by
  let T := trimmed q A S
  have h (i : X) (hi : i ∈ alone A T) :
      999*q ≤ 1000*(direct A S i + ∑ j ∈ T, R A i j * echo A S i j) := by
    have hx := p.strong_out (mem_sdiff.mp (solo_out hi)).2
    linarith only [p.strong_many hx,p.solo_load p.new_holes hi]
  have hh := isum_lo h
  rw [← mul_sum,sum_add_distrib] at hh
  unfold T at hh
  apply (mul_le_mul_iff_left₀ p.pos).mp
  linarith only [hh,p.solo_mixed hn,p.direct_count p.new_holes,
    mul_le_mul_of_nonneg_right (p.tiny_n hn) (sq_nonneg q),sq_nonneg q]

end Refined

end Full

end
end HMY
