module

public import HMY.ExtraMoment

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

open Matrix

include p
lemma twist_matrix : adj (twist B) = adj (miss B) * adj B := by
  ext i j
  obtain ⟨x,hx⟩ := p.get i
  rw [adj_left,p.single_of hx,sum_singleton,adj_apply,adj_apply,p.row hx]

/-- The two traces are counted on the same rational positive eigenspace
of the fixed-point-free involution. -/
theorem total_trace (hq : 6 ≤ q) (hn : ¬IsSquare (q-1)) :
    (#(loops B):ℤ) + #(loops (twist B)) = 2*(q+1) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by have := p.size; nlinarith)
  have hnX : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let W := adj (miss B)
  have hw : W * W = 1 := perm_square _ (miss_symmetric B) p.single
  have hd : Regular 0 (miss B) := by simp [Regular,f,p.single,miss_symmetric]
  have hj : allJ X * W = allJ X := by simpa [W] using allJ_mul_adj hd
  have hj' : W * allJ X = allJ X := by simpa [W] using adj_mul_allJ hd
  have hC : adj B * W = W * adj B := regular_commute p.free p.sym p.reg
  let H := (1/2:ℚ) • ((1:QM X)+W)
  have hs : H*H=H := by
    unfold H
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add W,
        Matrix.mul_one,hw]
    module
  have hm : H * adj B = adj B * H := by
    unfold H
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,hC]
  have hh : allJ X * H = allJ X := by
    unfold H; rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,hj]; module
  have hh' : H * allJ X = allJ X := by
    unfold H; rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,hj']; module
  let P := H - unitProj X
  have hp : P*P = P := by
    have h₁ : H * unitProj X = unitProj X := by rw [unitProj,Matrix.mul_smul,hh']
    have h₂ : unitProj X * H = unitProj X := by rw [unitProj,Matrix.smul_mul,hh]
    unfold P
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hs,h₁,h₂,unit_proj_sq,sub_self,sub_zero]
  have hc : P * adj B = adj B * P := by
    unfold P
    rw [Matrix.sub_mul,Matrix.mul_sub,hm,unit_commute p.reg]
  have he : allJ X * P = 0 := by
    unfold P
    rw [Matrix.mul_sub,hh,unitProj,Matrix.mul_smul,allJ_mul_allJ,smul_smul,
      inv_mul_cancel₀ hnX,one_smul,sub_self]
  have hwp : W * P = P := by
    have ht : W * H = H := by
      unfold H
      rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,hw,add_comm W]
    unfold P
    rw [Matrix.mul_sub,ht,unitProj,Matrix.mul_smul,hj']
  have hv : adj B * adj B * P = ((q:ℚ)-1) • P := by
    rw [regular_square p.free p.sym p.reg,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,he,hwp]
    module
  have hns := Rat.isSquare_intCast_iff.not.mpr hn
  push_cast at hns
  have ht := (projected_trace hp hc hv hns).1
  have hu : adj B * unitProj X = ((q:ℚ)+1) • unitProj X := by
    rw [unitProj,Matrix.mul_smul,adj_mul_allJ p.reg,smul_comm]
  unfold P H at ht
  rw [Matrix.mul_sub,trace_sub,hu,trace_smul,unit_proj_trace,smul_eq_mul,mul_one,
    Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,hC,← p.twist_matrix,
    trace_smul,trace_add,smul_eq_mul,trace_adj,trace_adj] at ht
  have hp' : (#(loops B):ℚ) + #(loops (twist B)) = 2*((q:ℚ)+1) := by
    unfold loops
    linarith only [ht]
  exact_mod_cast hp'

theorem square_minus (hq : 6 ≤ q) : IsSquare (q-1) := by
  by_contra hn
  have ht := p.total_trace hq hn
  have h := p.many_loops hq ht
  have h' := p.flipped.many_loops hq (by rw [p.twice,add_comm]; exact ht)
  omega

end OneExtra

end
end HMY
