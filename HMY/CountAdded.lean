module

public import HMY.EdgePaths

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

/-- One edge outside the subgraph, in the first position. -/
def singleArc (A : Board X X) (z : Quad X) : Prop :=
  z.2.1 ∉ A z.1 ∧ z.2.2.1 ∈ A z.2.1 ∧ z.2.2.2 ∈ A z.2.2.1 ∧ z.1 ∈ A z.2.2.2
instance (A : Board X X) : DecidablePred (singleArc A) := by
  intro z; unfold singleArc; infer_instance

def multArc (A : Board X X) (z : Quad X) : Prop :=
  z ∉ squares A ∧ ¬ singleArc A z ∧ ¬ singleArc A (rotateSq z) ∧
    ¬ singleArc A (rotateSq (rotateSq z)) ∧ ¬ singleArc A (rotateSq (rotateSq (rotateSq z)))
instance (A : Board X X) : DecidablePred (multArc A) := by
  intro z; unfold multArc; infer_instance

def extraSquares (G A : Board X X) := (squares G).filter (multArc A)
def pathBill (G A : Board X X) := ∑ p ∈ sheet G \ sheet A, paths A p.1 p.2

lemma single_fiber (a : Plain A) (en : Enlarge A G)
    (p : X × X) (hp : p ∈ sheet G \ sheet A) :
    (#(((squares G).filter (singleArc A)).filter (fun z => (z.1,z.2.1)=p)):ℤ) =
      paths A p.1 p.2 := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp hp
  rw [mem_sheet] at he hn
  rw [← chain_card a]
  congr 1
  refine card_bij' (fun z _ => (z.2.2.2,z.2.2.1))
    (fun t _ => (p.1,p.2,t.2,t.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j,k,l⟩ hh
    obtain ⟨h1,h2⟩ := mem_filter.mp hh
    obtain ⟨_,_,h3,h4,h5⟩ := mem_filter.mp h1
    have hij : (i,j) = p := h2
    subst p
    exact mem_chain.mpr ⟨a.flip h5,h3,a.flip h4⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,h⟩ := mem_chain.mp h
    have h1 : p.1 ≠ y := fun e => hn (a.flip (e.symm ▸ hy))
    have h2 : p.2 ≠ x := fun e => hn (e.symm ▸ hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨in_squares.mpr
      ⟨he,en _ hy,en _ (a.flip h),en _ (a.flip hx),h1,h2⟩,hn,hy,a.flip h,a.flip hx⟩,rfl⟩
  · rintro ⟨i,j,k,l⟩ hh
    have he' : (i,j) = p := (mem_filter.mp hh).2
    subst p; rfl
  · rintro ⟨i,j⟩ _; rfl

lemma single_total (a : Plain A) (en : Enlarge A G) :
    (#((squares G).filter (singleArc A)):ℤ) = pathBill G A := by
  have le (z : Quad X) (hz : z ∈ (squares G).filter (singleArc A)) :
      (z.1,z.2.1) ∈ sheet G \ sheet A := by
    rcases z with ⟨i,j,k,l⟩
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨mem_sheet.mpr (in_squares.mp hz).1,fun h => hh.1 (mem_sheet.mp h)⟩
  rw [card_eq_sum_card_fiberwise (s:=(squares G).filter (singleArc A)) (t:=sheet G \ sheet A)
    (f:=fun z => (z.1,z.2.1)) (fun x hx => le x hx),Nat.cast_sum]
  exact sum_congr rfl (single_fiber a en)

lemma square_identity (a : Plain A) (en : Enlarge A G) :
    (#(squares G):ℤ) = #(squares A) + 4*pathBill G A + (#(extraSquares G A):ℤ) := by
  let P := singleArc A
  let P₁ := fun z => P (rotateSq z)
  let P₂ := fun z => P₁ (rotateSq z)
  let P₃ := fun z => P₂ (rotateSq z)
  have he (z : Quad X) (hz : z ∈ squares G) :
      (1:ℤ) = (if z ∈ squares A then 1 else 0) + (if P z then 1 else 0) +
        (if P₁ z then 1 else 0) + (if P₂ z then 1 else 0) + (if P₃ z then 1 else 0) +
        (if multArc A z then 1 else 0) := by
    rcases z with ⟨i,j,k,l⟩
    obtain ⟨_,_,_,_,h1,h2⟩ := in_squares.mp hz
    simp only [P₃,P₂,P₁,P,rotateSq,multArc,singleArc,in_squares,around]
    by_cases h3 : j ∈ A i <;> by_cases h4 : k ∈ A j <;> by_cases h5 : l ∈ A k <;>
      by_cases h6 : i ∈ A l <;> simp [h1,h2,h3,h4,h5,h6]
  have hh := sum_congr (s₁:=squares G) rfl he
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr (square_sub en)] at hh
  have h3 : #((squares G).filter P₃) = #((squares G).filter P₂) := rotate_card G P₂
  have h2 : #((squares G).filter P₂) = #((squares G).filter P₁) := rotate_card G P₁
  have h1 : #((squares G).filter P₁) = #((squares G).filter P) := rotate_card G P
  simp only [h3,h2,h1] at hh
  unfold extraSquares
  rw [← single_total a en]
  linarith only [hh]

theorem count_by_added (g : Plain G) (a : Plain A) (en : Enlarge A G) :
    8*(copies G:ℤ) = 8*(copies A:ℤ) + 4*pathBill G A + (#(extraSquares G A):ℤ) := by
  rw [← full_count g,← full_count a,square_identity a en]

lemma charge_added (g : Plain G) (a : Plain A) (en : Enlarge A G)
    {b r : ℤ} (hb : 0 ≤ b)
    (h : ∀ x y, y ∈ G x → y ∉ A x → r ≤ b * paths A x y) :
    loss G A * r ≤ 2*b*((copies G:ℤ)-copies A) := by
  have ht (z : X × X) (hz : z ∈ sheet G \ sheet A) : r ≤ b*paths A z.1 z.2 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    exact h _ _ (mem_sheet.mp h1) (fun hh => h2 (mem_sheet.mpr hh))
  have hl := isum_lo ht
  rw [← mul_sum,← pathBill,← loss] at hl
  have he : pathBill G A ≤ 2*((copies G:ℤ)-copies A) := by
    have := count_by_added g a en
    omega
  linarith only [hl,mul_le_mul_of_nonneg_left he hb]

lemma extra_two (h : around G i j k l) (h1 : j ∉ A i) (h2 : k ∉ A j) :
    (i,j,k,l) ∈ extraSquares G A := by
  refine mem_filter.mpr ⟨in_squares.mpr h,?_⟩
  simp [multArc,singleArc,rotateSq,around,h1,h2]


end
end HMY
