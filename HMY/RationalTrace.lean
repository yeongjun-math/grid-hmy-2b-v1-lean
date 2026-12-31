module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

abbrev QM (X : Type) := Matrix X X ℚ

/-- The rational form of a projection onto a square-root sector. -/
structure Sector (b : ℚ) (P T : QM X) : Prop where
  pp : P * P = P
  tp : T * P = T
  pt : P * T = T
  tt : T * T = b • P

variable {b : ℚ} {P T : QM X}

lemma Sector.split_pair (sec : Sector b P T) (hn : ¬ IsSquare b)
    {i j : X} (ha : P i j ≠ 0) :
    ∃ R : QM X, R * R = R ∧ R * P = R ∧ P * R = R ∧ T * R = R * T ∧
      R.trace = 2 ∧ (T * R).trace = 0 ∧ R.col j = P.col j := by
  let a := P i j
  let c := T i j
  let D := a*(b*a) - c*c
  have hD : D ≠ 0 := by
    intro h
    apply hn
    refine ⟨c/a,?_⟩
    have ha' : a ≠ 0 := ha
    unfold D at h
    field_simp
    linarith
  let u := P.col j
  let v := T.col j
  let w := D⁻¹ • (a • T.row i - c • P.row i)
  let z := w ᵥ* T
  have Pu : P *ᵥ u = u := by unfold u; rw [← col_mul_eq_mulVec_col,sec.pp]
  have Pv : P *ᵥ v = v := by unfold v; rw [← col_mul_eq_mulVec_col,sec.pt]
  have Tu : T *ᵥ u = v := by unfold u v; rw [← col_mul_eq_mulVec_col,sec.tp]
  have Tv : T *ᵥ v = b • u := by
    unfold v u
    rw [← col_mul_eq_mulVec_col,sec.tt,col_smul,Pi.smul_apply]
  have wP : w ᵥ* P = w := by
    unfold w
    rw [smul_vecMul,sub_vecMul,smul_vecMul,smul_vecMul,← row_mul_eq_vecMul_row,
        ← row_mul_eq_vecMul_row,sec.tp,sec.pp]
  have zP : z ᵥ* P = z := by unfold z; rw [vecMul_vecMul,sec.tp]
  have zT : z ᵥ* T = b • w := by unfold z; rw [vecMul_vecMul,sec.tt,vecMul_smul,wP]
  have wu : w ⬝ᵥ u = 0 := by
    unfold w u
    rw [smul_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    change D⁻¹ * (a * (T*P) i j - c * (P*P) i j) = 0
    rw [sec.tp,sec.pp]
    unfold a c
    ring
  have wv : w ⬝ᵥ v = 1 := by
    unfold w v
    rw [smul_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    change D⁻¹ * (a * (T*T) i j - c * (P*T) i j) = 1
    rw [sec.tt,sec.pt,Matrix.smul_apply,smul_eq_mul]
    exact inv_mul_cancel₀ hD
  have zu : z ⬝ᵥ u = 1 := by unfold z; rw [← dotProduct_mulVec,Tu,wv]
  have zv : z ⬝ᵥ v = 0 := by unfold z; rw [← dotProduct_mulVec,Tv,dotProduct_smul,wu,smul_zero]
  let R := vecMulVec u z + vecMulVec v w
  have TR : T * R = vecMulVec v z + b • vecMulVec u w := by
    unfold R
    rw [Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,Tu,Tv,smul_vecMulVec]
  refine ⟨R,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold R
    simp only [Matrix.add_mul,Matrix.mul_add,vecMulVec_mul_vecMulVec,zu,zv,wu,wv,one_smul,
      zero_smul,vecMulVec_zero,add_zero,zero_add]
  · unfold R
    rw [Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,zP,wP]
  · unfold R
    rw [Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,Pu,Pv]
  · rw [TR]
    unfold R
    rw [Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,zT,vecMulVec_smul b u w,add_comm]
  · unfold R
    rw [trace_add,trace_vecMulVec,trace_vecMulVec,dotProduct_comm u,dotProduct_comm v,zu,wv]
    norm_num
  · rw [TR,trace_add,trace_smul,trace_vecMulVec,trace_vecMulVec,dotProduct_comm u,dotProduct_comm v,
        zv,wu,smul_zero,add_zero]
  · have hz : z j = 1 := by
      have h := congrFun zP j
      exact h.symm.trans zu
    have hw : w j = 0 := by
      have h := congrFun wP j
      exact h.symm.trans wu
    funext k
    simp [R,vecMulVec_apply,hz,hw,u]

lemma Sector.reduce (sec : Sector b P T) {R : QM X}
    (rr : R * R = R) (rp : R * P = R) (pr : P * R = R)
    (tr : T * R = R * T) : Sector b (P-R) (T * (P-R)) := by
  have pp : (P-R)*(P-R) = P-R := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,sec.pp,rp,pr,rr,sub_self,sub_zero]
  have c : (P-R)*T = T*(P-R) := by rw [Matrix.sub_mul,Matrix.mul_sub,sec.pt,sec.tp,tr]
  refine ⟨pp,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,pp]
  · rw [← Matrix.mul_assoc,c,Matrix.mul_assoc,pp]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc T (P-R) T,c,
        ← Matrix.mul_assoc T T,sec.tt,Matrix.smul_mul,
        Matrix.mul_sub P,sec.pp,pr,Matrix.smul_mul,pp]

/-- A rational square root on the range of a rational idempotent has trace zero
    and even-dimensional range whenever the scalar is nonsquare. -/
theorem sector_trace {P T : QM X} (sec : Sector b P T) (hn : ¬ IsSquare b) :
    T.trace = 0 ∧ ∃ m : ℕ, P.trace = 2*(m : ℚ) := by
  classical
  by_cases hz : P = 0
  · have ht := sec.tp
    rw [hz,Matrix.mul_zero] at ht
    rw [hz,← ht]
    exact ⟨trace_zero _ _,0,by simp⟩
  obtain ⟨i,j,ha⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    exact hz (Matrix.ext fun i j => h i j)
  obtain ⟨R,rr,rp,pr,tr,hr,ht,hj⟩ := sec.split_pair hn ha
  have drop : #{l | (P-R).col l ≠ 0} < #{l | P.col l ≠ 0} := by
    apply Finset.card_lt_card
    constructor
    · intro l hl
      simp only [mem_filter,mem_univ,true_and] at hl ⊢
      intro h
      have he : R.col l = 0 := by
        have hs := congrArg (fun A : QM X => A.col l) rp
        change (R * P).col l = R.col l at hs
        rw [col_mul_eq_mulVec_col,h,mulVec_zero] at hs
        exact hs.symm
      exact hl (by simp [col_sub,h,he])
    · intro h
      have he : P.col j ≠ 0 := fun e => ha (congrFun e i)
      have := h (show j ∈ (univ.filter fun l => P.col l ≠ 0) by simp [he])
      have hx := (mem_filter.mp this).2
      exact hx (by simp [col_sub,hj])
  obtain ⟨hz,m,hm⟩ := sector_trace (sec.reduce rr rp pr tr) hn
  rw [Matrix.mul_sub,sec.tp,trace_sub,ht,sub_zero] at hz
  rw [trace_sub,hr] at hm
  refine ⟨hz,m+1,?_⟩
  push_cast
  linarith
termination_by #{l | P.col l ≠ 0}
decreasing_by exact drop

/-- A version convenient for a commuting projection. -/
theorem projected_trace {C P : QM X} (hp : P*P=P) (hc : P*C=C*P)
    (hs : C*C*P=b • P) (hn : ¬ IsSquare b) :
    (C*P).trace = 0 ∧ ∃ m : ℕ, P.trace = 2*(m : ℚ) := by
  apply sector_trace _ hn
  refine ⟨hp,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,hp]
  · rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,hp]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc C P C,hc,← Matrix.mul_assoc C C,
        Matrix.mul_assoc (C*C),hp,hs]

end
end HMY
