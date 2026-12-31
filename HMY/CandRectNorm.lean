module

public import HMY.CandModerate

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


lemma block_dual (g : Plain A) (L S J : Finset X) (D E : Wt X) :
    innerOn (block A L D) E S J = innerOn D (block A S E) L J := by
  unfold innerOn block
  simp only [sum_mul,mul_sum]
  have he (i : X) : (∑ j ∈ J, ∑ l ∈ L, line A i l * D l j * E i j) =
      ∑ l ∈ L, ∑ j ∈ J, line A i l * D l j * E i j := sum_comm
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  rw [line_sym g i l]; ring

namespace Settled
variable (p : Settled q r d A S)
include p

lemma small_input (hd : nn D) (T J : Finset X) :
    area (block A S D) T J ≤ 2*r*q*area D S J := by
  have hh : area (R A) S S ≤ q^2 :=
    p.areaSS.trans (by linarith only [mul_le_mul_of_nonneg_right p.scale.le p.pos.le])
  have hb := block_bound p.plain hd p.pos.le hh T J
  have he := diagonal_bound A T D S J (fun i _ => p.touch_le T i)
  have hc := column_budget D S J
  have ht : (#S:ℤ)+3*q ≤ 2*r*q := by
    linarith only [p.width,mul_le_mul_of_nonneg_right p.big p.pos.le,p.pos]
  linarith only [hb,he,hc,mul_le_mul_of_nonneg_right ht (area_nn D S J)]

lemma small_output (hd : nn D) (L J : Finset X) :
    area (block A L D) S J ≤ 2*r*q*area D L J := by
  let W := block A L D
  have hi := block_dual p.plain L S J D W
  have he : innerOn W W S J = area W S J := by simp [innerOn,area,sq]
  change innerOn W W S J = _ at hi
  have hh := innerOn_cs D (block A S W) L J
  rw [← hi,he] at hh
  have hn : nn W := block_nn A L hd
  have hm := mul_le_mul_of_nonneg_left (p.small_input hn L J) (area_nn D L J)
  change area W S J ≤ _
  by_cases hp : 0 < area W S J
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hh,hm]
  exact (le_of_not_gt hp).trans (mul_nonneg (by have := p.rp; have := p.pos; positivity)
    (area_nn _ _ _))

lemma small_col (hd : nn D) (L : Finset X) (j : X) :
    ∑ i ∈ S, (block A L D i j)^2 ≤ 2*r*q*∑ i ∈ L, (D i j)^2 := by
  simpa only [area,sum_singleton] using p.small_output hd L {j}

end Settled

end Full

end
end HMY
