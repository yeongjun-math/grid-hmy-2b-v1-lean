module

public import HMY.CandMassTriple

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


namespace Candidate
variable (p : Candidate q A)
include p

lemma box_eq (i : X) :
    tile (R A) (A i) (A i) = row (turns A univ) i := by
  change box _ _ _ = _
  rw [p.opposite,row]
  apply sum_congr rfl; intro j _
  rw [turns_full,tax]; ring

lemma box_price (i : X) :
    tile (R A) (A i) (A i) = 2*errors A i + row (tax A) i := by
  rw [p.box_eq,row,errors,row]
  simp only [turns_full,sum_add_distrib,← mul_sum]
  ring

lemma box_cap (i : X) : 4*tile (R A) (A i) (A i) ≤ (#(squares A):ℤ) := by
  let D := turns A univ
  have h : A i ⊆ univ \ {i} := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _,by simpa using p.plain.ne hj⟩
  have hs : tile D {i} {i} = 0 := by simp [D,tile,stripe,turns,pairs,meetOff]
  have he := tile_split D {i} {i}
  simp only [hs,add_zero,sum_singleton] at he
  have hh := wt_partition (turns_sym A univ) {i}
  change wt D = _ at hh
  rw [turn_total p.plain] at hh
  have hm := tile_mono (turns_nn A univ) h h
  have ht : tile D (A i) (A i) = tile (tax A) (A i) (A i) + 2*tile (R A) (A i) (A i) :=
    turn_cost _ _ _
  unfold D at *
  linarith only [he,hh,hs,hm,ht,p.box_eq i,tile_nn (tax_nn A) (A i) (A i)]

lemma large_deg (i : X) : 2*(q*negW q A i) ≤ q^2 + 405*q := by
  have h := p.box_cap i
  rw [p.box_price] at h
  have hu := p.cycles_max
  have hv := nn.row_nn (tax_nn A) i
  rcases max_choice (-f q A i) 0 with h'|h' <;> rw [negW,h']
  · linarith only [h,hu,hv,p.signed i,(abs_le.mp (p.c_bound i)).2,
      Int.natCast_nonneg (#(miss A i)),p.pos]
  linarith only [sq_nonneg q,p.pos]

lemma excess_degree (i : X) : 10*negW q A i ≤ 6*q := by
  apply (mul_le_mul_iff_right₀ p.pos).mp
  linarith only [p.large_deg i,mul_le_mul_of_nonneg_right
    (show 10^4 ≤ q by have := p.large; omega) p.pos.le,p.pos]

end Candidate

end Full

end
end HMY
