module

public import HMY.InnerSum

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

variable {S : Finset X} {i j u v x y : X}

/-- Count at an advantageous rotation. This argument uses only the
ordered tuples, without choosing a representative for every unoriented copy. -/
lemma use_rotation (G : Board X X) (P : Quad X → Prop) [DecidablePred P]
    (h : ∀ i j k l, around G i j k l →
      P (i,j,k,l) ∨ P (j,k,l,i) ∨ P (k,l,i,j) ∨ P (l,i,j,k)) :
    (#(squares G):ℤ) ≤ 4*(#((squares G).filter P):ℤ) := by
  let P₁ := fun z => P (rotateSq z)
  let P₂ := fun z => P₁ (rotateSq z)
  let P₃ := fun z => P₂ (rotateSq z)
  have he (z : Quad X) (hz : z ∈ squares G) :
      (1:ℤ) ≤ (if P z then 1 else 0) + (if P₁ z then 1 else 0) +
        (if P₂ z then 1 else 0) + (if P₃ z then 1 else 0) := by
    have hh : P z ∨ P₁ z ∨ P₂ z ∨ P₃ z := by
      rcases z with ⟨i,j,k,l⟩
      exact h i j k l (in_squares.mp hz)
    split_ifs <;> first | omega | tauto
  have hh := sum_le_sum he
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole] at hh
  have h3 : #((squares G).filter P₃) = #((squares G).filter P₂) := rotate_card G P₂
  have h2 : #((squares G).filter P₂) = #((squares G).filter P₁) := rotate_card G P₁
  have h1 : #((squares G).filter P₁) = #((squares G).filter P) := rotate_card G P
  simp only [h3,h2,h1] at hh
  linarith only [hh]

def selectOpp (F : Finset (Quad X)) (i k : X) :=
  F.filter fun z => z.1=i ∧ z.2.2.1=k

lemma by_opp (F : Finset (Quad X)) (I T : Finset X)
    (h : ∀ z ∈ F, z.1 ∈ I ∧ z.2.2.1 ∈ T) :
    (#F:ℤ) = ∑ i ∈ I, ∑ k ∈ T, (#(selectOpp F i k):ℤ) := by
  have hh := card_eq_sum_card_fiberwise (s:=F) (t:=I ×ˢ T)
    (f:=fun z => (z.1,z.2.2.1)) fun x hx => mem_product.mpr (h x hx)
  rw [hh,Nat.cast_sum,sum_product]
  simp only [selectOpp,Prod.mk.injEq]

lemma internal_cycles (g : Plain G) (I : Finset X) (F : Finset (Quad X))
    (hf : F ⊆ squares G) (h : ∀ z ∈ F, z.1 ∈ I ∧ z.2.2.1 ∈ I) :
    (#F:ℤ) ≤ 2*∑ i ∈ I, ∑ k ∈ I, (R G i k)^2 := by
  rw [by_opp F I I h,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  apply le_trans (Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ hf)))
  rw [R_fiber g]
  have hr := R_nn G i k
  by_cases h : R G i k = 0
  · simp [h]
  nlinarith [show 1 ≤ R G i k by omega]

namespace Screen
variable (a : Screen q h m w G S)
include a

lemma external_fiber (F : Finset (Quad X)) (hf : F ⊆ squares G)
    (h : ∀ z ∈ F, z.2.1 ∉ S) (i k : X) :
    (#(selectOpp F i k):ℤ) ≤ R G i k := by
  by_cases he : selectOpp F i k = ∅
  · rw [he,card_empty,Nat.cast_zero]; exact R_nn _ _ _
  have aux {x y : X} (hx : (i,x,k,y) ∈ F) :
      x ∈ (G i ∩ G k) \ S ∧ y ∈ G i ∩ G k ∧ x ≠ y ∧ i ≠ k := by
    obtain ⟨a1,b,c,d,e,f⟩ := in_squares.mp (hf hx)
    exact ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨a1,a.toPlain.flip b⟩,h _ hx⟩,
      mem_inter.mpr ⟨a.toPlain.flip d,c⟩,f,e⟩
  obtain ⟨⟨i',x,k',y⟩,hx⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
  change i'=i at h1
  change k'=k at h2
  subst i' k'
  obtain ⟨hx',hy,hne,hik⟩ := aux hx
  have sub : selectOpp F i k ⊆
      ((G i ∩ G k).erase x).image (fun z => (i,x,k,z)) := by
    rintro ⟨i',x',k',y'⟩ hz
    obtain ⟨hz,h1,h2⟩ := mem_filter.mp hz
    change i'=i at h1
    change k'=k at h2
    subst i' k'
    obtain ⟨hx'',hy',hn',_⟩ := aux hz
    have ht := card_le_one.mp (a.free_out hik) _ hx'' _ hx'
    subst x'
    exact mem_image.mpr ⟨y',mem_erase.mpr ⟨hn'.symm,hy'⟩,rfl⟩
  have hv : #(selectOpp F i k) ≤ #((G i ∩ G k).erase x) :=
    (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_sdiff.mp hx').1] at hv
  have := R_nn G i k
  have := R_le (G:=G) hik
  omega

lemma external_cycles (I : Finset X) (F : Finset (Quad X))
    (hf : F ⊆ squares G) (h : ∀ z ∈ F, z.1 ∈ I ∧ z.2.2.1 ∉ S ∧ z.2.1 ∉ S) :
    (#F:ℤ) ≤ ∑ i ∈ I, outer G S i := by
  have hc (z) (hz : z ∈ F) : z.1 ∈ I ∧ z.2.2.1 ∈ univ \ S :=
    ⟨(h z hz).1,mem_sdiff.mpr ⟨mem_univ _,(h z hz).2.1⟩⟩
  rw [by_opp F I (univ \ S) hc]
  exact sum_le_sum fun i _ => sum_le_sum fun k _ =>
    a.external_fiber F hf (fun z hz => (h z hz).2.2) i k

end Screen


end Removal

end
end HMY
