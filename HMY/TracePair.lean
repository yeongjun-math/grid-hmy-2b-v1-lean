module

public import HMY.Averages

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

lemma nonsquare_two {q : ℤ} (h : 4 ∣ q) :
    ¬IsSquare ((q:ℚ)-2) ∧ ¬IsSquare ((q:ℚ)+2) := by
  have no (z : ℤ) (hz : z=q-2 ∨ z=q+2) : ¬ IsSquare z := by
    obtain ⟨l,hl⟩ := h
    rintro ⟨r,e⟩
    let m := r/2
    rcases (show r=2*m ∨ r=2*m+1 by unfold m; omega) with hr|hr
    · have hsq : r*r = 4*(m*m) := by rw [hr]; ring
      omega
    · have hsq : r*r = 4*(m*m+m)+1 := by rw [hr]; ring
      omega
  have hm := Rat.isSquare_intCast_iff.not.mpr (no (q-2) (Or.inl rfl))
  have hp := Rat.isSquare_intCast_iff.not.mpr (no (q+2) (Or.inr rfl))
  push_cast at hm hp
  exact ⟨hm,hp⟩

/-- Only the extremal eigenvalues of the two-regular leave enter this test. -/
structure TwoSides (q : ℤ) : Prop where
  even : 2 ∣ q
  left : ¬ IsSquare ((q:ℚ)-2)
  right : ¬ IsSquare ((q:ℚ)+2)

lemma TwoSides.ofFour {q : ℤ} (h : 4 ∣ q) : TwoSides q :=
  ⟨dvd_trans (by decide : (2:ℤ) ∣ 4) h,(nonsquare_two h).1,(nonsquare_two h).2⟩

def unitProj (X : Type) [Fintype X] : QM X := (Fintype.card X:ℚ)⁻¹ • allJ X

lemma unit_proj_sq [Nonempty X] : unitProj X * unitProj X = unitProj X := by
  have hn : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [unitProj,Matrix.mul_smul,Matrix.smul_mul,allJ_mul_allJ,smul_smul _ (Fintype.card X:ℚ),
      inv_mul_cancel₀ hn,one_smul]

lemma unit_proj_trace [Nonempty X] : (unitProj X).trace = 1 := by
  have hn : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (allJ X).trace = (Fintype.card X:ℚ) := by simp [trace,Matrix.diag]
  rw [unitProj,trace_smul,ht,smul_eq_mul,inv_mul_cancel₀ hn]

lemma unit_commute {q : ℤ} {B : Board X X} (hr : Regular q B) :
    unitProj X * adj B = adj B * unitProj X := by
  rw [unitProj,Matrix.smul_mul,Matrix.mul_smul,allJ_mul_adj hr,adj_mul_allJ hr]

namespace Turn
variable {D : Board X X} (s : Turn D)

lemma J_eigen (hd : Regular 1 D) :
    allJ X * adj D = (2*(1:ℚ)) • allJ X := by
  rw [allJ_mul_adj hd]
  norm_num

lemma W_comm (a : ℚ) : adj D * s.proj a = s.proj a * adj D :=
  (s.proj_commute rfl a).symm

lemma minus_trace {q : ℤ} {B : Board X X}
    (hn : ¬IsSquare ((q:ℚ)+2)) (hd : Regular 1 D)
    (hm : adj B * adj D = adj D * adj B)
    (hs : adj B * adj B = (q:ℚ) • (1 : QM X) + allJ X - adj D) :
    (adj B * s.proj (-1)).trace = 0 := by
  have he : allJ X * s.proj (-1) = 0 := by
    rw [s.proj_mul (a := 1) (by norm_num) (J_eigen hd)]
    norm_num
  have hv : adj B * adj B * s.proj (-1) = ((q:ℚ)+2) • s.proj (-1) := by
    rw [hs,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,he,
      s.W_comm,s.proj_adj (a := -1) (by norm_num)]
    module
  exact (projected_trace (s.proj_square (by norm_num)) (s.proj_commute hm _) hv hn).1

lemma plus_trace [Nonempty X] {q : ℤ} {B : Board X X}
    (hn : ¬IsSquare ((q:ℚ)-2)) (hd : Regular 1 D) (hr : Regular q B)
    (hm : adj B * adj D = adj D * adj B)
    (hs : adj B * adj B = (q:ℚ) • (1 : QM X) + allJ X - adj D) :
    (adj B * s.proj 1).trace = (q:ℚ)+1 := by
  have hnX : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hj : allJ X * s.proj 1 = allJ X := by
    rw [s.proj_mul (a := 1) (by norm_num) (J_eigen hd)]
    norm_num
  have hj' : s.proj 1 * allJ X = allJ X := by
    rw [s.proj_commute (M := allJ X) (by rw [allJ_mul_adj hd,adj_mul_allJ hd]),hj]
  let P := s.proj 1 - unitProj X
  have hp : P*P = P := by
    have h₁ : s.proj 1 * unitProj X = unitProj X := by rw [unitProj,Matrix.mul_smul,hj']
    have h₂ : unitProj X * s.proj 1 = unitProj X := by rw [unitProj,Matrix.smul_mul,hj]
    unfold P
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,s.proj_square (by norm_num),
        h₁,h₂,unit_proj_sq,sub_self,sub_zero]
  have hc : P * adj B = adj B * P := by
    unfold P
    rw [Matrix.sub_mul,Matrix.mul_sub,s.proj_commute hm,unit_commute hr]
  have he : allJ X * P = 0 := by
    unfold P
    rw [Matrix.mul_sub,hj,unitProj,Matrix.mul_smul,allJ_mul_allJ,smul_smul,
      inv_mul_cancel₀ hnX,one_smul,sub_self]
  have hw : adj D * P = (2:ℚ) • P := by
    unfold P
    rw [Matrix.mul_sub,s.W_comm,s.proj_adj (a := 1) (by norm_num),unitProj,
      Matrix.mul_smul,adj_mul_allJ hd]
    norm_num
    module
  have hv : adj B * adj B * P = ((q:ℚ)-2) • P := by
    rw [hs,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,he,hw]
    module
  have ht := (projected_trace hp hc hv hn).1
  have hu : adj B * unitProj X = ((q:ℚ)+1) • unitProj X := by
    rw [unitProj,Matrix.mul_smul,adj_mul_allJ hr,smul_comm]
  unfold P at ht
  rw [Matrix.mul_sub,trace_sub,hu,trace_smul,unit_proj_trace,smul_eq_mul,mul_one] at ht
  exact sub_eq_zero.mp ht

theorem odd_trace [Nonempty X] {q : ℤ} {B : Board X X}
    (hq : TwoSides q) (hd : Regular 1 D) (hr : Regular q B)
    (hm : adj B * adj D = adj D * adj B)
    (hs : adj B * adj B = (q:ℚ) • (1 : QM X) + allJ X - adj D) :
    (s.oddSum * adj B).trace = 2*(orderOf s.T:ℚ)*((q:ℚ)+1) := by
  have h₁ := hq.left
  have h₂ := hq.right
  rw [s.proj_delta,trace_mul_comm, Matrix.mul_smul,Matrix.mul_sub,trace_smul,trace_sub,
      s.plus_trace h₁ hd hr hm hs,s.minus_trace h₂ hd hm hs,sub_zero,smul_eq_mul]

end Turn

end
end HMY
