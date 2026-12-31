module

public import HMY.CandClean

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

def bunch (A : Board X X) (S : Finset X) (i : X) :=
  (clean A S).filter (fun x => hub A x = i)
def groups (A : Board X X) (S : Finset X) (i : X) := (#(bunch A S i):ℤ)
def major (A : Board X X) (S : Finset X) :=
  S.filter (fun i => 7 ≤ groups A S i)

namespace Holes
variable (p : Holes q A S)
include p

lemma group_clean (hx : x ∈ bunch A S i) : x ∈ clean A S :=
  (mem_filter.mp hx).1

lemma group_adj (hx : x ∈ bunch A S i) : x ∈ A i := by
  obtain ⟨hc,he⟩ := mem_filter.mp hx
  rw [← he]; exact p.swap (p.clean_hub hc)

lemma group_high (hi : i ∈ major A S) : i ∈ S := (mem_filter.mp hi).1

lemma group_compare (hx : x ∈ bunch A S i) (hy : y ∈ clean A S)
    (ha : y ∈ A i) (hn : x ∉ A (hub A y)) : mate A x ∈ A y := by
  have hc := (mem_filter.mp hx).1
  have he := p.compare hc y
  rw [(mem_filter.mp hx).2,p.complete (clean_out hy),ite_self,zero_add,
    single_val (R_nn A) (clean_R hy),single_val (U_nn A) (clean_U hy)] at he
  have h₀ : hub A y ∉ A x := fun h => hn (p.swap h)
  change line A y (mate A x) - line A y i =
    ind (A x) (mate A y) - ind (A x) (hub A y) at he
  have hi := p.swap ha
  by_contra hh
  simp [line,ind,h₀,hi,hh] at he
  split at he <;> omega

lemma group_common (i : X) (hn : j ≠ i) :
    (#(bunch A S i ∩ A j):ℤ) ≤ 2 := by
  have hs : bunch A S i ∩ A j ⊆ (A j ∩ A i) ∩ (univ \ S) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hb,p.group_adj ha⟩,clean_out (mem_filter.mp ha).1⟩
  exact (Int.ofNat_le.mpr (card_le_card hs)).trans (p.partial_code hn)

lemma group_large (hi : i ∈ major A S) (hy : y ∈ A i ∩ clean A S) (hz : z ∈ A i ∩ clean A S)
    (hh : hub A y ≠ i) (hk : hub A z ≠ i) : y=z := by
  by_contra hn
  let T := bunch A S i
  let B := T.filter (fun x => mate A x ∈ A y ∩ A z)
  have h₁ : (#B:ℤ) ≤ 2 := by
    have ht : B ⊆ clean A S := fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
    have hs : B.image (mate A) ⊆ (A y ∩ A z) ∩ (univ \ S) := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_inter.mpr ⟨(mem_filter.mp hx).2,clean_out (clean_pair (ht hx))⟩
    have hu := card_le_card hs
    rw [card_image_of_injOn ((clean_inj A S).mono (show (↑B:Set X) ⊆ ↑(clean A S) from ht))] at hu
    exact (Int.ofNat_le.mpr hu).trans (p.partial_code hn)
  have he : T ⊆ (T ∩ A (hub A y)) ∪ (T ∩ A (hub A z)) ∪ B := by
    intro x hx
    by_cases ht : x ∈ A (hub A y)
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,ht⟩))
    by_cases hu : x ∈ A (hub A z)
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,hu⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_inter.mpr
      ⟨p.group_compare hx (mem_inter.mp hy).2 (mem_inter.mp hy).1 ht,
       p.group_compare hx (mem_inter.mp hz).2 (mem_inter.mp hz).1 hu⟩⟩)
  have h₂ : (#(T ∩ A (hub A y)):ℤ) ≤ 2 := p.group_common i hh
  have h₃ : (#(T ∩ A (hub A z)):ℤ) ≤ 2 := p.group_common i hk
  have h₄ := card_le_card he
  have h₅ := card_union_le (T ∩ A (hub A y) ∪ T ∩ A (hub A z)) B
  have h₆ := card_union_le (T ∩ A (hub A y)) (T ∩ A (hub A z))
  have h₇ : 7 ≤ (#T:ℤ) := (mem_filter.mp hi).2
  omega

lemma group_tight (hi : i ∈ major A S) :
    touch A (clean A S) i ≤ groups A S i + 1 := by
  have he : #((A i ∩ clean A S) \ bunch A S i) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hc,hd⟩ := mem_sdiff.mp hy
    exact p.group_large hi ha hc
      (fun h => hb (mem_filter.mpr ⟨(mem_inter.mp ha).2,h⟩))
      (fun h => hd (mem_filter.mpr ⟨(mem_inter.mp hc).2,h⟩))
  have hh := cut_bound (A i ∩ clean A S) (bunch A S i)
  unfold touch groups
  omega

end Holes

end Full

end
end HMY
