module

public import HMY.LiftShield

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

def Supported (S : Finset X) (D : Wt X) : Prop := ∀ i j, i ∉ S ∨ j ∉ S → D i j = 0

namespace Tight
variable (p : Tight q C)
include p

lemma choose_alone (hs : 100*(#S:ℤ) ≤ q) : ∃ g : X → X, ∀ i, g i ∈ alone C S i := by
  have h (i : X) : ∃ x, x ∈ alone C S i := by
    obtain ⟨x,hx,_⟩ := p.alone_pick (T := ∅) hs i (by simp)
    exact ⟨x,hx⟩
  exact Classical.axiomOfChoice h

lemma read_one (hd : Close q C D) (hx : x ∈ alone C (shield q C D) i)
    (hy : y ∉ shield q C D) : left C (rot C D) x y = rot C D i y := by
  obtain ⟨hm,_,hu⟩ := p.lone_mem hx
  apply sum_eq_single_of_mem _ hm
  intro t ht hn
  exact p.shielded hd (fun e => hn (hu _ e ht)) hy

lemma compare_on (hd : Close q C D) (hx : x ∈ alone C (shield q C D) i)
    (hy : y ∈ alone C (shield q C D) j) (ho : x ∉ obstacle C D y) :
    rot C D i y = rot C D j x := by
  have h₁ := (p.lone_mem hx).2.1
  have h₂ := (p.lone_mem hy).2.1
  have hh := p.quiet hd.sym ((p.outside_row h₂).trans (p.outside_row h₁).symm) ho
  rw [rot,p.read_one hd hy h₁,p.read_one hd hx h₂] at hh
  omega

lemma constant_on (hd : Close q C D) (hy : y ∈ alone C (shield q C D) j)
    (hz : z ∈ alone C (shield q C D) j) (i : X) :
    rot C D i y = rot C D i z := by
  have hc : #(obstacle C D y ∪ obstacle C D z) ≤ 200 := by
    have := card_union_le (obstacle C D y) (obstacle C D z)
    have := p.obstacle_card hd.bound y
    have := p.obstacle_card hd.bound z
    omega
  obtain ⟨x,hx,ho⟩ := p.alone_pick (p.shield_card hd) i hc
  rw [mem_union] at ho
  rw [p.compare_on hd hx hy (fun h => ho (Or.inl h)),
    p.compare_on hd hx hz (fun h => ho (Or.inr h))]

lemma mirror (hd : Close q C D) (hx : x ∈ alone C (shield q C D) i)
    (hy : y ∈ alone C (shield q C D) j) : rot C D i y = rot C D j x := by
  obtain ⟨z,hz,ho⟩ := p.alone_pick (p.shield_card hd) i
    ((p.obstacle_card hd.bound y).trans (by norm_num : 64 ≤ 200))
  rw [p.compare_on hd hz hy ho,p.constant_on hd hz hx]

lemma adjust (hd : Close q C D) :
    ∃ B : Wt X, Sym B ∧ Supported (shield q C D) B ∧ Supported (shield q C D) (rot C (D+B)) := by
  let S := shield q C D
  obtain ⟨g,hg⟩ := p.choose_alone (p.shield_card hd)
  let B : Wt X := fun i j => if i ∈ S ∧ j ∈ S then rot C D i (g j) else 0
  have bs : Sym B := by
    intro i j
    unfold B
    simp only [and_comm,p.mirror hd (hg i) (hg j)]
  have hs : Supported S B := by
    intro i j h
    exact ite_eq_right (fun e => h.elim (fun hi => hi e.1) fun hj => hj e.2)
  have hr (i y : X) (hy : y ∉ S) : rot C (D+B) i y = 0 := by
    have hzero : left C B i y = 0 := sum_eq_zero fun t _ => hs t y (Or.inr hy)
    rw [rot_add,Pi.add_apply,Pi.add_apply,show rot C B i y = left C B i y - left C B y i from rfl,hzero]
    by_cases hi : i ∈ S
    · obtain ⟨x,hx,ho⟩ := p.alone_pick (p.shield_card hd) i
        ((p.obstacle_card hd.bound y).trans (by norm_num : 64 ≤ 200))
      have hx' := (p.lone_mem hx).2.1
      have hh := p.quiet hd.sym ((p.outside_row hy).trans (p.outside_row hx').symm) ho
      have he : left C (rot C D) y x = left C B y i := by
        apply sum_congr rfl
        intro t _
        by_cases ht : t ∈ S
        · exact (p.constant_on hd hx (hg i) t).trans
            (show rot C D t (g i) = B t i by simp [B,ht,hi])
        · rw [p.shielded hd ht hx',hs _ _ (Or.inl ht)]
      rw [rot,p.read_one hd hx hy,he] at hh
      omega
    have hz : left C B y i = 0 := sum_eq_zero fun t _ => hs t i (Or.inr hi)
    rw [p.shielded hd hi hy,hz]; ring
  refine ⟨B,bs,hs,fun i y h => ?_⟩
  rcases h with hi | hy
  · rw [skew,hr y i hi,neg_zero]
  · exact hr i y hy

end Tight

end Lift

end
end HMY
