module

public import HMY.Boards

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- A full column meeting no other deficient row. We use its exact incident weight. -/
def ordinary (q : ℤ) (B : Board X Y) (i : X) : Finset Y :=
  (B i).filter (fun x => f q (dual B) x = 0 ∧ c q (dual B) x = f q B i)

def forced (q h : ℤ) (B : Board X Y) (i : X) : Finset Y :=
  univ.filter (fun p => h + f q B i < fullR q B i p)

lemma ordinary_size (hB : Free B) (bd : Bounded q B)
    (he : Fintype.card X = Fintype.card Y) (i : X) :
    q+1 - 2 * deficit q B ≤ (#(ordinary q B i) : ℤ) := by
  let S := (thin q B).erase i
  let U := S.biUnion (fun j => B i ∩ B j)
  have hS : (#S : ℤ) + f q B i ≤ deficit q B :=
    mass_other bd S i (notMem_erase _ _) (fun j hj => mem_thin.mp (mem_of_mem_erase hj))
  have hU : #U ≤ #S := by
    calc
      #U ≤ ∑ j ∈ S, #(B i ∩ B j) := card_biUnion_le
      _ ≤ ∑ _j ∈ S, 1 := sum_le_sum fun j hj => hB i j (mem_erase.mp hj).1.symm
      _ = #S := by simp
  have hs : B i \ (thin q (dual B) ∪ U) ⊆ ordinary q B i := by
    intro x hx
    obtain ⟨hix,hn⟩ := mem_sdiff.mp hx
    have hn' : x ∉ thin q (dual B) := fun h => hn (mem_union_left _ h)
    have hz : f q (dual B) x = 0 :=
      le_antisymm (not_lt.mp (mt mem_thin.mpr hn')) (bd.2 x)
    refine mem_filter.mpr ⟨hix,hz,?_⟩
    unfold c
    rw [dual_dual]
    apply sum_eq_single_of_mem i (mem_dual.mpr hix)
    intro j hj hji
    have ht : j ∉ thin q B := by
      intro hm
      exact hn (mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_erase.mpr ⟨hji,hm⟩,mem_inter.mpr ⟨hix,mem_dual.mp hj⟩⟩))
    exact le_antisymm (not_lt.mp (mt mem_thin.mpr ht)) (bd.1 j)
  have hT := card_thin_le bd.dual_bd
  rw [deficit_dual q B he] at hT
  have h₁ := card_le_card hs
  have h₂ := card_union_le (thin q (dual B)) U
  have h₃ : #(B i) ≤ #(B i \ (thin q (dual B) ∪ U)) + #(thin q (dual B) ∪ U) :=
    card_le_card_sdiff_add_card
  unfold f at hS
  omega

lemma ordinary_miss (hB : Free B)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h) {i : X} {x : Y}
    (hx : x ∈ ordinary q B i) :
    (#(miss (dual B) x) : ℤ) = h + f q B i := by
  obtain ⟨_,hf,hc⟩ := mem_filter.mp hx
  rw [degree hB.dual_free q h sy, hf,hc,mul_zero,add_zero]

lemma forced_in (hB : Free B) (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    {i : X} {x : Y} (hx : x ∈ ordinary q B i) :
    forced q h B i ⊆ miss (dual B) x := by
  obtain ⟨hi,hf,_⟩ := mem_filter.mp hx
  intro p hp
  apply forcing hB q hi hf
  rw [ordinary_miss hB sy hx]
  exact (mem_filter.mp hp).2

lemma fullR_sum_bound (hB : Free B) (q : ℤ) {i : X} {x : Y}
    (hix : x ∈ B i) (hx : f q (dual B) x = 0) :
    (#(fullMiss q B i) : ℤ) ≤ ∑ p ∈ miss (dual B) x, fullR q B i p := by
  let T := miss (dual B) x
  have hh : fullMiss q B i ⊆ T.biUnion (fun p => fullMiss q B i ∩ dual B p) := by
    intro t ht
    obtain ⟨p,hp,hmem⟩ := mem_biUnion.mp (cover hB q hix hx ht)
    exact mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨ht,hmem⟩⟩
  have hb : #(fullMiss q B i) ≤ ∑ p ∈ T, #(fullMiss q B i ∩ dual B p) :=
    (card_le_card hh).trans card_biUnion_le
  simpa [T,fullR] using (Int.ofNat_le.mpr hb)

lemma forced_cover (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    {i : X} {x : Y} (hx : x ∈ ordinary q B i) :
    (q+1) * f q B i + h - deficit q B ≤
      (#(forced q h B i) : ℤ)*(q+1) +
      (h+f q B i - #(forced q h B i))*(h+f q B i) := by
  let T := miss (dual B) x
  let P := forced q h B i
  have hp : P ⊆ T := forced_in hB sy hx
  have ht : (#T : ℤ) = h+f q B i := ordinary_miss hB sy hx
  obtain ⟨hix,hf,_⟩ := mem_filter.mp hx
  have total := (fullMiss_lower hB bd sx i).trans (fullR_sum_bound hB q hix hf)
  have u : ∑ p ∈ P, fullR q B i p ≤ (#P : ℤ)*(q+1) := by
    calc
      _ ≤ ∑ _p ∈ P, (q+1) := by
        apply sum_le_sum
        intro p _
        apply le_trans _ (card_le_k bd.dual_bd p)
        exact Int.ofNat_le.mpr (card_le_card inter_subset_right)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have w : ∑ p ∈ T \ P, fullR q B i p ≤ ((#T : ℤ)-#P)*(h+f q B i) := by
    calc
      _ ≤ ∑ _p ∈ T \ P, (h+f q B i) := by
        apply sum_le_sum
        intro p hm
        exact le_of_not_gt fun hg => (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨mem_univ _,hg⟩)
      _ = _ := by
        have hcard : (#(T \ P) : ℤ) = (#T : ℤ) - #P := by
          have := card_sdiff_add_card_eq_card hp
          omega
        rw [sum_const,nsmul_eq_mul,hcard]
  have split := add_le_add w u
  rw [sum_sdiff hp,ht,add_comm (((h+f q B i)-(#P : ℤ))*(h+f q B i))] at split
  exact total.trans split

/-- Pure integer deduction: more than half the deficit is forced. -/
lemma majority {q D h t s : ℤ} (hh : 0 ≤ h) (ht : 0 < t) (htd : t ≤ D)
    (hs : 0 ≤ s) (hq : D+h^2+2*h+2 ≤ q)
    (hcov : (q+1)*t+h-D ≤ s*(q+1)+(h+t-s)*(h+t)) :
    t < 2*s := by
  by_contra! hn
  have hsq : 0 ≤ h*(h-1) := by
    rcases eq_or_ne h 0 with h0|h0
    · rw [h0]; simp
    · exact mul_nonneg hh (by omega)
  by_cases ht1 : t=1
  · have hs0 : s=0 := by omega
    rw [hs0,ht1] at hcov
    nlinarith
  have h₁ := mul_nonneg (show 0 ≤ t-2 by omega)
    (show 0 ≤ D-t+h*(h-1) by omega)
  have h₂ := mul_nonneg (show 0 ≤ t-2*s by omega)
    (show 0 ≤ q+1-h-t by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_left hq ht.le
  nlinarith

lemma forced_majority (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    (hh : 0 ≤ h) (hq : 3*deficit q B+h ≤ q)
    (hq' : deficit q B+h^2+2*h+2 ≤ q)
    {i : X} (hi : 0 < f q B i) :
    f q B i < 2 * (#(forced q h B i) : ℤ) := by
  have he : Fintype.card X = Fintype.card Y := by omega
  have ho := ordinary_size hB bd he i
  have hd := def_le bd i
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(ordinary q B i) by omega)
  exact majority hh hi hd (Int.natCast_nonneg _) hq' (forced_cover hB bd sx sy hx)

end
end HMY
