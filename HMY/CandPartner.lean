module

public import HMY.CandFirst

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

open Twin (dotAt)

def buddy (D : Wt X) (i : X) :=
  if h : ∃ j, 0 < D i j then Classical.choose h else i
def mate (A : Board X X) := buddy (R A)
def hub (A : Board X X) := buddy (U A)

lemma buddy_pos (h : 0 < D i j) : 0 < D i (buddy D i) := by
  have hh : ∃ j, 0 < D i j := ⟨j,h⟩
  rw [buddy,dite_eq_left hh]
  exact Classical.choose_spec hh

lemma buddy_match (hd : nn D) (hi : row D i ≤ 1) (h₁ : 0 < D i j) : buddy D i = j := by
  have h₂ := buddy_pos h₁
  by_contra hn
  have hs : ({buddy D i,j}:Finset X) ⊆ univ := subset_univ _
  have he := weight_mono (hd i) hs
  rw [sum_insert (by simp [hn] : buddy D i ∉ ({j}:Finset X)),sum_singleton] at he
  unfold row at hi; omega

lemma unit_val (hd : nn D) (hi : row D i = 1) (j : X) :
    D i j = dotAt (buddy D i) j := by
  obtain ⟨x,hx⟩ := Twin.unit_sum (hd i) hi
  have ht : 0 < D i x := by simp [hx,dotAt]
  rw [buddy_match hd hi.le ht]
  exact hx j

lemma buddy_one (hd : nn D) (hi : row D i = 1) : D i (buddy D i) = 1 := by
  rw [unit_val hd hi]; simp [dotAt]

lemma single_val (hd : nn D) (hi : row D i = 1) (S : Finset X) :
    stripe D S i = ind S (buddy D i) := by
  simp [stripe,unit_val hd hi,dotAt,ind]

lemma single_left (hd : nn D) (hs : Sym D) (hi : row D i = 1) (A : Board X X) (j : X) :
    left A D j i = line A j (buddy D i) := by
  rw [left_sym hs]; exact single_val hd hi _

lemma single_image (hd : nn D) (hs : Sym D) (hi : row D i = 1)
    (h' : row D (buddy D i) = 1) : buddy D (buddy D i) = i := by
  apply buddy_match hd h'.le
  rw [hs,buddy_one hd hi]; norm_num

def tidy (A : Board X X) (S : Finset X) := (far A (R A) (univ \ S)).filter
  (fun i => row (R A) i = 1 ∧ row (U A) i = 1)
def clean (A : Board X X) (S : Finset X) :=
  (tidy A S).filter (fun i => mate A i ∈ tidy A S)

lemma tidy_mem (hi : i ∈ tidy A S) : i ∈ univ \ S := far_mem (mem_filter.mp hi).1
lemma tidy_R (hi : i ∈ tidy A S) : row (R A) i = 1 := (mem_filter.mp hi).2.1
lemma tidy_U (hi : i ∈ tidy A S) : row (U A) i = 1 := (mem_filter.mp hi).2.2
lemma tidy_mate (hi : i ∈ tidy A S) : mate A i ∈ univ \ S ∧ mate A i ∉ A i := by
  obtain ⟨_,x,hx,ha,he⟩ := mem_filter.mp (mem_filter.mp hi).1
  rw [mate,buddy_match (R_nn _) (tidy_R hi).le he]
  exact ⟨hx,ha⟩
lemma clean_tidy (hi : i ∈ clean A S) : i ∈ tidy A S := (mem_filter.mp hi).1
lemma clean_out (hi : i ∈ clean A S) : i ∈ univ \ S := tidy_mem (clean_tidy hi)
lemma clean_R (hi : i ∈ clean A S) : row (R A) i = 1 := tidy_R (clean_tidy hi)
lemma clean_U (hi : i ∈ clean A S) : row (U A) i = 1 := tidy_U (clean_tidy hi)
lemma clean_flip (hi : i ∈ clean A S) : mate A (mate A i) = i :=
  single_image (R_nn _) (R_sym _) (clean_R hi) (tidy_R (mem_filter.mp hi).2)
lemma clean_pair (hi : i ∈ clean A S) : mate A i ∈ clean A S :=
  mem_filter.mpr ⟨(mem_filter.mp hi).2,by rw [clean_flip hi]; exact clean_tidy hi⟩
lemma clean_inj (A : Board X X) (S : Finset X) : Set.InjOn (mate A) (↑(clean A S)) := by
  intro x hx y hy he
  exact (clean_flip hx).symm.trans ((congrArg (mate A) he).trans (clean_flip hy))



lemma mate_unit (hi : i ∈ clean A S) : R A i (mate A i) = 1 :=
  buddy_one (R_nn A) (clean_R hi)
lemma hub_unit (hi : i ∈ clean A S) : U A i (hub A i) = 1 :=
  buddy_one (U_nn A) (clean_U hi)
lemma unique_hub (hi : i ∈ clean A S) (hj : 0 < U A i j) : hub A i = j :=
  buddy_match (U_nn A) (clean_U hi).le hj
lemma unique_mate (hi : i ∈ clean A S) (hj : 0 < R A i j) : mate A i = j :=
  buddy_match (R_nn A) (clean_R hi).le hj

lemma Holes.clean_loss (p : Holes q A S) :
    (#(univ \ clean A S):ℤ) ≤ 3*(#(univ \ tidy A S):ℤ) := by
  let B := tidy A S \ clean A S
  let L := univ \ tidy A S
  have hh : (#(univ \ clean A S):ℤ) ≤ (#L:ℤ) + #B := by
    apply cover_card
    intro i hi
    by_cases ht : i ∈ tidy A S
    · exact Or.inr (mem_sdiff.mpr ⟨ht,(mem_sdiff.mp hi).2⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,ht⟩)
  have hb : (#B:ℤ) ≤ 2*(#L:ℤ) := by
    apply p.thin.cover_count (Or.inl rfl) (fun i hi => tidy_mem (mem_sdiff.mp hi).1)
    intro i hi _
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
    exact ⟨mate A i,(tidy_mate ht).1,mem_sdiff.mpr ⟨mem_univ _,
      fun he => hn (mem_filter.mpr ⟨ht,he⟩)⟩,by
        change 0 < R A i (buddy (R A) i)
        rw [buddy_one (R_nn _) (tidy_R ht)]
        norm_num⟩
  unfold L at hh hb
  omega

namespace Holes
variable (p : Holes q A S)
include p
lemma in_hubs (hi : i ∈ clean A S) : hub A i ∈ S := by
  by_contra hn
  have := p.clear i (clean_out hi) (hub A i) (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  have := hub_unit hi
  omega

lemma clean_hub (hi : i ∈ clean A S) : hub A i ∈ A i := by
  obtain ⟨j,hj,he⟩ := p.odd_pair (p.complete (clean_out hi))
  rcases he with hr|hu
  · rw [← unique_mate hi hr] at hj
    exact ((tidy_mate (clean_tidy hi)).2 hj).elim
  rwa [unique_hub hi hu]

lemma compare (hi : i ∈ clean A S) (j : X) :
    line A j (mate A i) - line A j (hub A i) =
      (if i ∈ A j then 0 else f q A j) + stripe (R A) (A i) j - stripe (U A) (A i) j := by
  have hc := p.comm j i
  rw [rot,rot,p.complete (clean_out hi),sub_zero,single_left (R_nn A) (R_sym A) (clean_R hi),
    single_left (U_nn A) (U_sym A) (clean_U hi),
    left_sym (R_sym A),left_sym (U_sym A)] at hc
  unfold line mate hub stripe at *
  omega

lemma c_clean (hi : i ∈ clean A S) : c q A i = 0 := by
  have hr : errors A i = 1 := clean_R hi
  have hu := clean_U hi
  rw [hole_row,p.signed,p.complete (clean_out hi),mul_zero] at hu
  omega
end Holes

end Full

end
end HMY
