module

public import HMY.CandBridgeBalance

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


lemma bridge_term (g : Plain A) (h : uniqueOn A (univ \ S)) (hi : i ∈ S) (hj : j ∈ S)
    (hl : l ∈ A i ∩ (univ \ S)) :
    R A l j ≤ line A i j * meetOn A (univ \ S) l j + meetOn A S l j - line A i j := by
  have hn : l ≠ j := fun e => (mem_sdiff.mp (mem_inter.mp hl).2).2 (e.symm ▸ hj)
  rw [repeat_off,← meetOff_cut A S,meetOff,meetOff,ite_eq_right hn,ite_eq_right hn]
  have hc := h.meet g l j
  rw [meetOff,ite_eq_right hn] at hc
  have ha := meetOn_nn A S l j
  have hb := meetOn_nn A (univ \ S) l j
  by_cases he : j ∈ A i
  · have h₁ : 0 < meetOn A S l j := Int.ofNat_lt.mpr (card_pos.mpr
      ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨g.flip (mem_inter.mp hl).1,g.flip he⟩,hi⟩⟩)
    rw [line_on he,one_mul]; omega
  rw [line_off he,zero_mul]; omega

lemma bridge_diag (g : Plain A) (h : uniqueOn A (univ \ S)) (i j : X) :
    block A (univ \ S) (meetOn A S) i j ≤
      touch A S j + touch A (univ \ S) i * line A i j := by
  rw [block_switch g,block_set]
  have hh (x : X) (_ : x ∈ A j ∩ S) :
      meetOn A (univ \ S) x i ≤ 1 + (if i=x then touch A (univ \ S) i else 0) := by
    by_cases hx : i=x
    · subst x; simp [meetOn,touch]
    have he := h.meet g x i
    rw [meetOff,ite_eq_right (Ne.symm hx)] at he
    simpa [hx] using he
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq,← touch] at he
  apply he.trans
  apply add_le_add le_rfl
  by_cases hi : i ∈ A j ∩ S
  · rw [ite_eq_left hi,line_on (g.flip (mem_inter.mp hi).1),mul_one]
  rw [ite_eq_right hi]
  exact mul_nonneg (touch_nn A _ i) (line_nn A i j)

lemma bridge_compare (g : Plain A) (h : uniqueOn A (univ \ S)) (hi : i ∈ S) (hj : j ∈ S) :
    block A (univ \ S) (R A) i j ≤ bridge A S i j + touch A S j := by
  have he := sum_le_sum (s:=A i ∩ (univ \ S)) fun _ hl => bridge_term g h hi hj hl
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← touch,
    ← block_set,← block_set,← block_set] at he
  change _ ≤ line A i j * block A (univ \ S) (meetOn A (univ \ S)) i j + _
  linarith only [he,bridge_diag g h i j]

end Full

end
end HMY
