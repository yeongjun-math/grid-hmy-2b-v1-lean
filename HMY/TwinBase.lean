module

public import HMY.ViaStability

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Twin

abbrev Wt (X : Type) := X → X → ℤ
variable {C : Board X X} {s i j k l m u v w x y z a b d e : X}
variable {F H D E : Wt X}

def cap (F H : Wt X) : Wt X := fun i j => min (F i j) (H i j)
def same (F H : Wt X) (i : X) := ∑ j, cap F H i j
def exc (F H : Wt X) := univ.filter fun i => ∃ j, 2 ≤ H i j - F i j

/-- A symmetric integral two-factor, with loops and double edges allowed,
commuting with the incidence board. -/
structure Layer (C : Board X X) (D : Wt X) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  sym : ∀ i j, D i j = D j i
  total : ∀ i, ∑ j, D i j = 2
  cross : ∀ i j, ∑ t ∈ C i, D j t = ∑ t ∈ C j, D i t

def Mix (D E : Wt X) : Prop :=
  ∀ i j, ∑ t, D i t * E j t = ∑ t, E i t * D j t

/-- The configuration obtained after completing the two defect matrices. -/
structure Duo (q : ℤ) (C : Board X X) (s : X) (F H : Wt X) : Prop where
  large : 1000 ≤ q
  even : 2 ∣ q
  size : (Fintype.card X : ℤ) = q^2 + q + 1
  deg : ∀ i, (#(C i) : ℤ) = q+1
  sym : dual C = C
  lone : ∀ i, i ∈ C i ↔ i = s
  blue : Layer C F
  red : Layer C H
  mix : Mix F H
  diag : ∀ i, F i i = H i i
  code : ∀ i j, i ≠ j → (#(C i ∩ C j) : ℤ) = 1 + H i j - F i j
  floor : 39*q ≤ 10 * ∑ i, same F H i
  ceil : 10 * ∑ i, same F H i ≤ 41*q
  few : 100*(#(exc F H) : ℤ) ≤ q

def dotAt (a j : X) : ℤ := if j = a then 1 else 0
def Row (D : Wt X) (i a b : X) : Prop := ∀ j, D i j = dotAt a j + dotAt b j

lemma Row.flip (r : Row D i a b) : Row D i b a :=
  fun j => (r j).trans (add_comm _ _)

lemma Row.pos (r : Row D i a b) : 0 < D i a := by
  rw [r]
  simp only [dotAt,ite_true]
  split <;> omega

lemma Row.mem (r : Row D i a b) (h : 0 < D i j) : j = a ∨ j = b := by
  rw [r] at h
  unfold dotAt at h
  split at h
  · exact Or.inl ‹_›
  split at h
  · exact Or.inr ‹_›
  omega

lemma Row.zero (r : Row D i a b) (ha : j ≠ a) (hb : j ≠ b) : D i j = 0 := by
  simp [r j,dotAt,ha,hb]

lemma Row.one (r : Row D i a b) (hn : a ≠ b) : D i a = 1 := by
  simp [r a,dotAt,hn]

lemma Row.two (r : Row D i a a) : D i a = 2 := by
  simp [r a,dotAt]

lemma Row.val (r : Row D i a b) (S : Finset X) :
    ∑ j ∈ S, D i j = (if a ∈ S then (1:ℤ) else 0) + (if b ∈ S then 1 else 0) := by
  unfold Row at r
  simp only [r, dotAt, sum_add_distrib, sum_ite_eq']

lemma Row.dot (r : Row D i a b) (w : X → ℤ) :
    ∑ j, D i j * w j = w a + w b := by
  unfold Row at r
  simp [r, dotAt,add_mul, sum_add_distrib]

lemma unit_sum {w : X → ℤ} (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ a, ∀ j, w j = dotAt a j := by
  have hp : ∃ a, 0 < w a := by
    by_contra! hh
    have := isum_hi (s := univ) (fun i _ => hh i)
    rw [mul_zero] at this
    omega
  obtain ⟨a,ha⟩ := hp
  have hm : ∀ j, dotAt a j ≤ w j := by
    intro j
    by_cases h : j = a
    · subst j
      simp only [dotAt,ite_true]
      omega
    simpa [dotAt,h] using hn j
  refine ⟨a,fun j => le_antisymm ?_ (hm j)⟩
  by_contra! he
  have h := sum_lt_sum (s := univ) (fun x _ => hm x) ⟨j,mem_univ _,he⟩
  simp [dotAt,ht] at h

namespace Layer
variable (L : Layer C D)
include L

lemma get (i : X) : ∃ j, 0 < D i j := by
  by_contra! hh
  have := isum_hi (s := univ) (fun j _ => hh j)
  rw [mul_zero,L.total] at this
  omega

lemma row (ha : 0 < D i a) : ∃ b, Row D i a b := by
  have hn (j : X) : 0 ≤ D i j - dotAt a j := by
    by_cases h : j = a
    · subst j
      simp only [dotAt,ite_true]
      omega
    simpa [dotAt,h] using L.nn i j
  obtain ⟨b,hb⟩ := unit_sum hn (by simp [sum_sub_distrib,L.total,dotAt])
  exact ⟨b,fun j => by have := hb j; omega⟩

lemma splitRow (i : X) : ∃ a b, Row D i a b := by
  obtain ⟨a,ha⟩ := L.get i
  exact ⟨a,L.row ha⟩

lemma full (ha : D i a = 2) : Row D i a a := by
  obtain ⟨b,hb⟩ := L.row (show 0 < D i a by omega)
  by_cases e : a=b
  · subst b; exact hb
  have := hb.one e
  omega

lemma both (ha : 0 < D i a) (hb : 0 < D i b) (h : a ≠ b) : Row D i a b := by
  obtain ⟨c,hc⟩ := L.row ha
  rcases hc.mem hb with e|e
  · exact (h e.symm).elim
  · rwa [e]

lemma upper (i j : X) : D i j ≤ 2 := by
  have h := single_le_sum (f := D i) (fun k _ => L.nn i k) (mem_univ j)
  rwa [L.total] at h

lemma symp (h : 0 < D i j) : 0 < D j i := by rwa [L.sym]

lemma one (h : D i a = 1) : ∃ b, a ≠ b ∧ Row D i a b := by
  obtain ⟨b,r⟩ := L.row (show 0 < D i a by omega)
  refine ⟨b,fun e => ?_,r⟩
  subst b
  have := r.two
  omega

lemma sub_le (i : X) (S : Finset X) : ∑ j ∈ S, D i j ≤ 2 :=
  (weight_total (L.nn i) _).trans_eq (L.total i)

lemma sees (hm : a ∈ C x) (i : X) : D i a ≤ ∑ t ∈ C i, D x t := by
  rw [L.cross]
  exact single_le_sum (fun t _ => L.nn i t) hm

lemma sees_all (h : 2 ≤ ∑ j ∈ S, D i j) (ha : 0 < D i a) : a ∈ S := by
  obtain ⟨b,r⟩ := L.row ha
  rw [r.val] at h
  split at h
  · assumption
  split at h <;> omega

lemma meets (h : 0 < ∑ j ∈ S, D i j) : ∃ a ∈ S, 0 < D i a := by
  by_contra! e
  have := isum_hi e
  rw [mul_zero] at this
  omega

end Layer

lemma Mix.flip (p : Mix D E) : Mix E D := fun i j => (p i j).symm

lemma Mix.exchange (p : Mix D E) (d₁ : Row D i a b) (d₂ : Row E i x y) (j : X) :
    E j a + E j b = D j x + D j y := by
  have h := p i j
  rwa [d₁.dot (E j),d₂.dot (D j)] at h

end Twin

end
end HMY
