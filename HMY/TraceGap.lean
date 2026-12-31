module

public import HMY.StrongTrace

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


open Matrix

/-- Split off a one-dimensional summand from a rational projection. -/
lemma integral_projection {P : QM X} (hp : P*P=P) : ∃ m : ℕ, P.trace = (m:ℚ) := by
  classical
  by_cases hz : P=0
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨i,j,ha⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    exact hz (Matrix.ext fun i j => h i j)
  let u := P.col j
  let w := (P i j)⁻¹ • P.row i
  let R := vecMulVec u w
  have pu : P *ᵥ u = u := by unfold u; rw [← col_mul_eq_mulVec_col,hp]
  have wp : w ᵥ* P = w := by unfold w; rw [smul_vecMul,← row_mul_eq_vecMul_row,hp]
  have wu : w ⬝ᵥ u = 1 := by
    unfold w u
    rw [smul_dotProduct]
    change (P i j)⁻¹*(P*P) i j=1
    rw [hp]
    exact inv_mul_cancel₀ ha
  have hrr : R*R=R := by unfold R; rw [vecMulVec_mul_vecMulVec,wu,one_smul]
  have hpr : P*R=R := by unfold R; rw [mul_vecMulVec,pu]
  have hrp : R*P=R := by unfold R; rw [vecMulVec_mul,wp]
  have ht : R.trace = 1 := by rw [show R=vecMulVec u w from rfl,trace_vecMulVec,dotProduct_comm,wu]
  have hj : R.col j = P.col j := by
    have hw : w j = 1 := by simpa [w,row] using inv_mul_cancel₀ ha
    funext k
    simp [R,vecMulVec_apply,hw,u]
  have drop : #{l | (P-R).col l ≠ 0} < #{l | P.col l ≠ 0} := by
    apply card_lt_card
    constructor
    · intro l hl
      simp only [mem_filter,mem_univ,true_and] at hl ⊢
      intro h
      have he : R.col l = 0 := by
        have hs := congrArg (fun M : QM X => M.col l) hrp
        change (R * P).col l = R.col l at hs
        rw [col_mul_eq_mulVec_col,h,mulVec_zero] at hs
        exact hs.symm
      exact hl (by simp [col_sub,h,he])
    · intro h
      have hx : P.col j ≠ 0 := fun e => ha (congrFun e i)
      have hx' := (mem_filter.mp (h (show j ∈ (univ.filter fun l => P.col l ≠ 0)
        by simp [hx]))).2
      exact hx' (by simp [col_sub,hj])
  have hd : (P-R)*(P-R)=P-R := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,hp,hrp,hpr,hrr,sub_self,sub_zero]
  obtain ⟨m,hm⟩ := integral_projection hd
  rw [trace_sub,ht] at hm
  refine ⟨m+1,?_⟩
  push_cast
  linarith
termination_by #{l | P.col l ≠ 0}
decreasing_by exact drop

lemma square_projector {P T : QM X} (s : ℚ) (hn : s ≠ 0) (t : Sector (s*s) P T) :
    ∃ m : ℕ, T.trace = s*(2*(m:ℚ)-P.trace) := by
  let R := s • P + T
  have hr : R*R=(2*s) • R := by
    unfold R
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,t.pp,
      Matrix.smul_mul,t.pt,Matrix.mul_smul,t.tp,t.tt]
    module
  have hh : ((2*s)⁻¹ • R)*((2*s)⁻¹ • R)=(2*s)⁻¹ • R := by
    rw [Matrix.smul_mul,Matrix.mul_smul,hr,smul_smul _ (2*s),inv_mul_cancel₀ (by positivity :
      (2:ℚ)*s ≠ 0),one_smul]
  obtain ⟨m,hm⟩ := integral_projection hh
  rw [trace_smul,smul_eq_mul] at hm
  have hm' := congrArg (fun x => 2*s*x) hm
  change 2*s*((2*s)⁻¹*R.trace) = 2*s*(m:ℚ) at hm'
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity : 2*s ≠ 0),one_mul] at hm'
  unfold R at hm'
  rw [trace_add,trace_smul,smul_eq_mul] at hm'
  exact ⟨m,by linarith only [hm']⟩

lemma scalar_gap {P C : QM X} {z : ℤ} (hp : P*P=P) (hc : P*C=C*P)
    (hs : C*C*P=(q:ℚ) • P) (ht : (C*P).trace=(z:ℚ)) (hq : 0 < q) (hz : z ≠ 0) :
    q ≤ z^2 := by
  have hsq : IsSquare (q:ℚ) := by
    by_contra hn
    have := (projected_trace hp hc hs hn).1
    exact hz (by exact_mod_cast ht.symm.trans this)
  obtain ⟨s,he⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hne : (s:ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by intro hs; rw [he,hs] at hq; simp at hq)
  have ht' : Sector ((s:ℚ)*s) P (C*P) := by
    rw [← Int.cast_mul,← he]
    refine ⟨hp,?_,?_,?_⟩
    · rw [Matrix.mul_assoc,hp]
    · rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,hp]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc C P C,hc,← Matrix.mul_assoc C C,
        Matrix.mul_assoc (C*C),hp,hs]
  obtain ⟨m,hm⟩ := square_projector _ hne ht'
  obtain ⟨n,hn⟩ := integral_projection hp
  rw [ht,hn] at hm
  have heq : z = s*(2*(m:ℤ)-(n:ℤ)) := by exact_mod_cast hm
  have hne' : 2*(m:ℤ)-(n:ℤ) ≠ 0 := fun h => hz (by rw [heq,h,mul_zero])
  have hh : (1:ℤ) ≤ (2*(m:ℤ)-(n:ℤ))^2 := by
    rcases lt_or_gt_of_ne hne' with hh|hh <;>
      nlinarith [show 2*(m:ℤ)-(n:ℤ) ≤ -1 ∨ 1 ≤ 2*(m:ℤ)-(n:ℤ) by omega]
  rw [heq,mul_pow,sq s,← he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hq.le



structure PlaneData (q : ℤ) (G B : Board X X) : Prop where
  large : 8 ≤ q
  even : 2 ∣ q
  size : (Fintype.card X:ℤ) = q^2+q+1
  l : Looped G B
  reg : Regular q B

namespace PlaneData
variable (p : PlaneData q G B)
include p

lemma polar : Polar q G := ⟨p.size,B,p.l,p.reg⟩
lemma absolute_lower : q+1 ≤ (#(loops B):ℤ) :=
  abs_number p.l.sym p.l.free p.reg p.size p.even (by have := p.large; omega)
lemma deficit_abs : target q - marks G = (#(loops B):ℤ)-(q+1) := by
  have hz : deficit q B = 0 := sum_eq_zero (fun i _ => p.reg.1 i)
  rw [deficit_eq,p.l.loop_sum,p.size] at hz
  unfold target
  linarith
lemma all_meet (i : X) : miss B i = ∅ := by
  have ht := regular_miss p.l.free p.reg (h:=0) (by rw [p.size,add_zero]) i
  apply card_eq_zero.mp
  omega

lemma gram : adj B * adj B = (q:ℚ) • (1:QM X) + allJ X := by
  have he : adj (miss B) = 0 := by
    ext i j
    simp [p.all_meet i]
  rw [regular_square p.l.free p.l.sym p.reg,he,sub_zero]

theorem gap (hn : marks G ≠ target q) : q ≤ (target q - marks G)^2 := by
  have hq := p.large
  have : Nonempty X := Fintype.card_pos_iff.mp (by have := p.size; nlinarith)
  have hnX : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let P : QM X := 1 - unitProj X
  have hp : P*P=P := by
    unfold P
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,unit_proj_sq,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one,sub_self,sub_zero]
  have hc : P * adj B = adj B * P := by
    unfold P
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,unit_commute p.reg]
  have he : allJ X * P = 0 := by
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,unitProj,Matrix.mul_smul,allJ_mul_allJ,smul_smul,
      inv_mul_cancel₀ hnX,one_smul,sub_self]
  have hs : adj B * adj B * P = (q:ℚ) • P := by
    rw [p.gram,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,he,add_zero]
  have hu : adj B * unitProj X = ((q:ℚ)+1) • unitProj X := by
    rw [unitProj,Matrix.mul_smul,adj_mul_allJ p.reg,smul_comm]
  have ht : (adj B * P).trace = ((target q - marks G : ℤ):ℚ) := by
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,hu,trace_smul,unit_proj_trace,smul_eq_mul,mul_one,
      trace_adj,p.deficit_abs]
    unfold loops
    push_cast
    rfl
  exact scalar_gap hp hc hs ht (by omega) (sub_ne_zero.mpr hn.symm)
end PlaneData


end
end HMY
