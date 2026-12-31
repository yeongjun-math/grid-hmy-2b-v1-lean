module

public import HMY.CandLow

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

def strong (q : ℤ) (A : Board X X) (S : Finset X) (i : X) : Prop :=
  f q A i = 0 ∧ 1000*pressure A i ≤ q ∧ 1000*touch A (univ \ clean A S) i ≤ q
def loose (q : ℤ) (A : Board X X) (S : Finset X) :=
  (univ \ (club q A S ∪ coreSet q A S)).filter (fun i =>
    q < q*gap q A i*2 + 1001*pressure A i ∨ q < 1000*touch A (univ \ clean A S) i)
def trimmed (q : ℤ) (A : Board X X) (S : Finset X) :=
  club q A S ∪ coreSet q A S ∪ loose q A S
lemma loose_out (hx : x ∈ loose q A S) :
    x ∉ club q A S ∧ x ∉ coreSet q A S :=
  not_or.mp (mt mem_union.mpr (mem_sdiff.mp (mem_filter.mp hx).1).2)
lemma club_sub (q : ℤ) (A : Board X X) (S : Finset X) : club q A S ⊆ trimmed q A S :=
  fun _ hi => mem_union_left _ (mem_union_left _ hi)
lemma core_sub (q : ℤ) (A : Board X X) (S : Finset X) : coreSet q A S ⊆ trimmed q A S :=
  fun _ hi => mem_union_left _ (mem_union_right _ hi)

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma unclean_tail : (#(univ.filter (fun i => q < 1000*touch A (univ \ clean A S) i)):ℤ)
    ≤ 10^11*e := by
  let B := univ \ clean A S
  let T := univ.filter (fun i => q < 1000*touch A B i)
  have he (i : X) (hi : i ∈ T) :
      q^4 ≤ 4*10^6*(q*touch A B i - (#B:ℤ))^2 := by
    have h₁ := (mem_filter.mp hi).2
    have h₂ : (#B:ℤ) ≤ 20*e*q := p.clean_count p.step
    have h₃ := mul_le_mul_of_nonneg_right p.next.early.small p.pos.le
    have hh : q^2 ≤ 2000*(q*touch A B i - (#B:ℤ)) := by
      linarith only [mul_le_mul_of_nonneg_left h₁.le p.pos.le,h₂,h₃,mul_pos p.ep p.pos]
    linarith only [(sq_le_sq₀ (sq_nonneg q) ((sq_nonneg q).trans hh)).mpr hh]
  have ht := cost_of_set (fun i => show 0 ≤ 4*10^6*(q*touch A B i - (#B:ℤ))^2 by positivity) he
  rw [← mul_sum] at ht
  have hh : (#B:ℤ) ≤ 20*e*q := p.clean_count p.step
  change (#T:ℤ) ≤ _
  apply (mul_le_mul_iff_left₀ (pow_pos p.pos 4)).mp
  linarith only [ht,p.variance B,mul_le_mul_of_nonneg_left hh (pow_pos p.pos 3).le,
    mul_pos p.ep (pow_pos p.pos 4)]

lemma small_loose : (#(loose q A S):ℤ) ≤ 10^8*b₀ := by
  let B := loose q A S
  let T := B.filter (fun i => q < q*gap q A i*2 + 1001*pressure A i)
  have he : ∀ i ∈ T, i ∉ club q A S ∧ i ∉ coreSet q A S := fun _ hi =>
    loose_out (mem_filter.mp hi).1
  have h := isum_lo (s:=T) (w:=fun i => q*gap q A i*2 + 1001*pressure A i) (a:=q)
    (fun i hi => (mem_filter.mp hi).2.le)
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum] at h
  have hc : (#T:ℤ) ≤ 10^7*b₀ := by
    apply (mul_le_mul_iff_left₀ p.pos).mp
    linarith only [h,p.weak_tags he,mul_le_mul_of_nonneg_left (p.minor_gap he) p.pos.le,
      mul_le_mul_of_nonneg_right p.scale.min_q (Int.natCast_nonneg (#T)),Int.natCast_nonneg (#T),
      mul_pos p.bp p.pos]
  have hi : (#B:ℤ) ≤ (#T:ℤ) + #(univ.filter (fun i => q < 1000*touch A (univ \ clean A S) i)) := by
    apply cover_card
    intro i hi
    rcases (mem_filter.mp hi).2 with h₁|h₂
    · exact Or.inl (mem_filter.mpr ⟨hi,h₁⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,h₂⟩)
  change (#B:ℤ) ≤ _
  linarith only [hc,hi,p.unclean_tail,p.next.small,p.ep]

lemma new_size : (#(trimmed q A S):ℤ) ≤ 3*q := by
  have h := card_union_le (club q A S) (coreSet q A S)
  have ht := card_union_le (club q A S ∪ coreSet q A S) (loose q A S)
  have := p.small_loose
  have := p.club_size
  have := (abs_le.mp p.many_core).2
  have := p.bdeep
  have := p.bp
  unfold trimmed
  omega

lemma strong_out (hi : i ∉ trimmed q A S) : strong q A S i := by
  obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hi)
  have hs : i ∈ univ \ (club q A S ∪ coreSet q A S) := mem_sdiff.mpr ⟨mem_univ _,ha⟩
  have hh : ¬(q < q*gap q A i*2 + 1001*pressure A i ∨
      q < 1000*touch A (univ \ clean A S) i) := fun h => hb (mem_filter.mpr ⟨hs,h⟩)
  push Not at hh
  have ht := pressure_nn A i
  have hf : f q A i = 0 := by
    by_contra hn
    have he : 1 ≤ gap q A i := by rw [gap,abs_eq_max_neg]; omega
    linarith only [hh.1,ht,mul_le_mul_of_nonneg_left he p.pos.le,p.pos]
  exact ⟨hf,by linarith only [hh.1,ht,mul_nonneg p.pos.le (gap_nn q A i)],hh.2⟩

end Refined

end Full

end
end HMY
