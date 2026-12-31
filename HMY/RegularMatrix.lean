module

public import HMY.RationalTrace
public import HMY.Boards

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

def adj (B : Board X Y) : Matrix X Y ℚ := Matrix.of fun i p => if p ∈ B i then 1 else 0
def allJ (X : Type) : QM X := Matrix.of fun _ _ => 1

@[simp] lemma adj_apply (B : Board X Y) (i : X) (p : Y) :
    adj B i p = if p ∈ B i then 1 else 0 := rfl
@[simp] lemma allJ_apply (i j : X) : allJ X i j = 1 := rfl

lemma adj_binary (B : Board X Y) (i : X) (p : Y) : adj B i p = 0 ∨ adj B i p = 1 := by
  simp only [adj_apply]
  split <;> simp

@[simp] lemma adj_dual (B : Board X Y) : adj (dual B) = (adj B)ᵀ := by
  ext i j
  simp

lemma adj_sym {B : Board X X} (hs : dual B = B) (i j : X) : adj B i j = adj B j i := by
  have hm := congrArg (fun A : QM X => A j i) (adj_dual B)
  rw [hs] at hm
  exact hm.symm

lemma miss_symmetric (B : Board X Y) : dual (miss B) = miss B := by
  funext i
  ext j
  rw [mem_dual,miss_comm]

lemma adj_left (B : Board X Y) (M : Matrix Y X ℚ) (i j : X) :
    (adj B * M) i j = ∑ t ∈ B i, M t j := by
  rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (p := fun t => t ∈ B i)]
  · simp
  · intro x _ hn
    by_contra hh
    simp [hh] at hn

lemma adj_right (B : Board X Y) (M : Matrix Y X ℚ) (i j : Y) :
    (M * adj B) i j = ∑ t ∈ dual B j, M i t := by
  simp [Matrix.mul_apply,dual,sum_filter]

lemma adj_gram (B : Board X Y) (i j : X) :
    (adj B * adj (dual B)) i j = (#(B i ∩ B j) : ℚ) := by
  rw [adj_left]
  simp only [adj_apply,mem_dual,sum_boole]
  congr 1

lemma allJ_mul_allJ : allJ X * allJ X = (Fintype.card X : ℚ) • allJ X := by
  ext
  simp [Matrix.mul_apply]

lemma adj_mul_allJ {q : ℤ} {B : Board X X} (hr : Regular q B) :
    adj B * allJ X = ((q : ℚ)+1) • allJ X := by
  ext i j
  have hd := hr.1 i
  unfold f at hd
  have hh : (#(B i) : ℚ) = (q:ℚ)+1 := by
    exact_mod_cast (show (#(B i) : ℤ) = q+1 by omega)
  rw [adj_left]
  simp [hh]

lemma allJ_mul_adj {q : ℤ} {B : Board X X} (hr : Regular q B) :
    allJ X * adj B = ((q : ℚ)+1) • allJ X := by
  ext i j
  have hd := hr.2 j
  unfold f at hd
  have hh : (#(dual B j) : ℚ) = (q:ℚ)+1 := by
    exact_mod_cast (show (#(dual B j) : ℤ) = q+1 by omega)
  rw [adj_right]
  simp [hh]

lemma regular_square {q : ℤ} {B : Board X X} (hB : Free B) (hs : dual B = B)
    (hr : Regular q B) :
    adj B * adj B = (q:ℚ) • (1 : QM X) + allJ X - adj (miss B) := by
  ext i j
  have hg := adj_gram B i j
  rw [hs] at hg
  rw [hg]
  have hd := hr.1 i
  unfold f at hd
  have hm := meet_count hB i j
  by_cases he : i=j
  · subst j
    simp
    exact_mod_cast (show (#(B i) : ℤ) = q+1 by omega)
  · simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,he,ite_false,
      smul_eq_mul,mul_zero,zero_add,allJ_apply,adj_apply]
    by_cases hh : j ∈ miss B i
    · rw [ite_eq_left hh]
      rw [ite_eq_right he,ite_eq_left hh] at hm
      norm_num at hm ⊢
      assumption
    · rw [ite_eq_right hh]
      rw [ite_eq_right he,ite_eq_right hh] at hm
      norm_num at hm ⊢
      assumption

lemma regular_commute {q : ℤ} {B : Board X X} (hB : Free B) (hs : dual B = B)
    (hr : Regular q B) :
    adj B * adj (miss B) = adj (miss B) * adj B := by
  have hm := Matrix.mul_assoc (adj B) (adj B) (adj B)
  rw [regular_square hB hs hr,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,adj_mul_allJ hr,
      allJ_mul_adj hr] at hm
  exact (sub_right_inj.mp hm).symm

lemma regular_miss {q h : ℤ} {B : Board X Y} (hB : Free B) (hr : Regular q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h) (i : X) :
    (#(miss B i) : ℤ) = h := by
  have hc : c q B i = 0 := sum_eq_zero fun x _ => hr.2 x
  rw [degree hB q h sx i,hr.1 i,hc]
  ring

lemma trace_miss_zero (B : Board X Y) : (adj (miss B)).trace = 0 := by
  simp [Matrix.trace,Matrix.diag]

lemma trace_adj (B : Board X X) :
    (adj B).trace = (#{i | i ∈ B i} : ℚ) := by
  simp [Matrix.trace,Matrix.diag]

lemma perm_square (D : Board X X) (hs : dual D = D) (hd : ∀ i, #(D i) = 1) :
    adj D * adj D = 1 := by
  ext i j
  have hg := adj_gram D i j
  rw [hs] at hg
  rw [hg, Matrix.one_apply]
  by_cases he : i=j
  · subst j; simp [hd]
  have ht : D i ∩ D j = ∅ := by
    by_contra hn
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hn
    have hc : #(dual D x) ≤ 1 := by rw [hs,hd]
    exact he (card_le_one.mp hc _ (mem_dual.mpr (mem_inter.mp hx).1) _
      (mem_dual.mpr (mem_inter.mp hx).2))
  simp [ht,he]

def negHalf (W : QM X) : QM X := (1/2:ℚ) • (1-W)

lemma half_left {W : QM X} (hw : W*W=1) : W * negHalf W = - negHalf W := by
  unfold negHalf
  rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,hw,← neg_sub 1 W,smul_neg]

lemma half_proj {W : QM X} (hw : W*W=1) : negHalf W * negHalf W = negHalf W := by
  unfold negHalf at *
  rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul, Matrix.mul_smul W,
    Matrix.mul_sub W,Matrix.mul_one,hw]
  ext
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  ring

lemma half_commute {C W : QM X} (hc : C*W=W*C) : negHalf W*C=C*negHalf W := by
  unfold negHalf
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,hc]

/-- A regular polarity with one missing partner would require a rational square
    root of q+1 on a space of odd dimension. -/
theorem exclude_one {q : ℤ} (hq : 4 ∣ q) (hn : ¬ IsSquare (q+1))
    (sx : (Fintype.card X : ℤ) = q^2+q+1+1)
    (B : Board X X) (hB : Free B) (hs : dual B = B) (hr : Regular q B) : False := by
  let W := adj (miss B)
  have hd (i : X) : #(miss B i) = 1 := by
    have h := regular_miss hB hr sx i
    omega
  have hw : W * W = 1 := perm_square _ (miss_symmetric B) hd
  have hj : allJ X * W = allJ X := by
    have hd' : Regular 0 (miss B) := by simp [Regular,f,hd,miss_symmetric]
    simpa [W] using allJ_mul_adj hd'
  have hz : allJ X * negHalf W = 0 := by
    unfold negHalf
    rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,hj,sub_self,smul_zero]
  have he : adj B * adj B * negHalf W = ((q:ℚ)+1) • negHalf W := by
    rw [regular_square hB hs hr,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,hz,half_left hw,add_zero,sub_neg_eq_add,add_smul,one_smul]
  have hns : ¬IsSquare ((q:ℚ)+1) := by
    rw [← Int.cast_one (R := ℚ),← Int.cast_add,Rat.isSquare_intCast_iff]
    exact hn
  obtain ⟨_,m,hm⟩ := projected_trace (half_proj hw) (half_commute (regular_commute hB hs hr)) he hns
  unfold negHalf W at hm
  rw [trace_smul,trace_sub,trace_miss_zero,trace_one,smul_eq_mul] at hm
  have hn' : (Fintype.card X : ℚ) = 4 * (m:ℚ) := by linarith
  have hcard : (Fintype.card X : ℤ) = 4 * (m:ℤ) := by exact_mod_cast hn'
  obtain ⟨l,hl⟩ := hq
  have hq2 : q^2 = 4*(4*l^2) := by rw [hl]; ring
  omega

end
end HMY
