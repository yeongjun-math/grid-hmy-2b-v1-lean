module

public import HMY.Merge

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma int_square (z : ℤ) : z ≤ z^2 := by
  rcases (show z ≤ 0 ∨ 1 ≤ z by omega) with h|h <;> nlinarith

theorem smaller (g : Simple G) (hq : 0 < q) (sz : (Fintype.card X : ℤ) = q^2+q) :
    2*marks G ≤ 2*target q - (q+1) := by
  have h1 := f_square g.free g.sym (h := -1) (q := q) (by omega)
  have h2 : deficit q G ≤ ∑ i, (f q G i)^2 := sum_le_sum fun _ _ => int_square _
  have h3 : q+1 ≤ 2*deficit q G := by
    apply le_of_mul_le_mul_left _ hq
    linarith
  rw [deficit_eq,sz] at h3
  unfold target
  linarith

lemma smaller_iso (g : Simple G) (hq : 0 < q) (sz : (Fintype.card X : ℤ) = q^2+q+1)
    {w : X} (hi : G w = ∅) : 2*marks G ≤ 2*target q - (q+1) := by
  have he := smaller (g.away_graph w) hq (by rw [card_other,sz]; omega)
  rw [away_count,mute_id g hi] at he
  exact he

lemma min_away (g : Simple G) (hq : 0 < q) (sz : (Fintype.card X : ℤ) = q^2+q+1)
    (hm : 4*(target q - marks G) ≤ q) (w : X) :
    q < 10*(#(G w) : ℤ) := by
  have he := smaller (g.away_graph w) hq (by rw [card_other,sz]; omega)
  rw [away_count,mute_count g] at he
  omega

theorem base_stability (g : Simple G) (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1)
    (hm : 4*(target q - marks G) ≤ q) : ∃ Q, Polar q Q ∧ Enlarge G Q := by
  obtain ⟨A,a,ex,he⟩ := score_best G g
  have hq := r.large.base
  have hd := dist_nn G A
  have ha : 4*(target q - marks A) ≤ q := by omega
  have ht : deficit q A ≤ 2*q-4 := by
    rw [deficit_eq,sz]
    unfold target at ha
    linarith
  have dm := min_away a (by omega : 0 < q) sz (by omega)
  rcases structural_bound a ex r (h := 0) (by omega) (by decide) (by decide) ht dm with
    ⟨i,w,S,T,t⟩|⟨_,B,hB⟩
  · have hl := smaller_iso (t.simple a) (by omega : 0 < q) sz (t.isolated a)
    have hu := t.near_marks a (by omega)
    omega
  · have p : Polar q A := ⟨sz,B,hB⟩
    have hp := p.cap r
    have := loss_nn G A
    unfold dist at he
    exact ⟨A,p,p.recover g (by omega)⟩

theorem unique_stability (g : Simple G) (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1)
    (hm : 4*(target q - marks G) ≤ q) : ∃! Q, Polar q Q ∧ Enlarge G Q := by
  obtain ⟨Q,p,h⟩ := base_stability g r sz hm
  have recov {A B : Board X X} (a : Polar q A) (b : Polar q B)
      (ha : Enlarge G A) (hb : Enlarge G B) : Enlarge B A := by
    have ht := loss_tri A G B
    have := marks_diff G A
    have := loss_enlarge ha
    have := loss_enlarge hb
    have := a.cap r
    have := r.large.base
    exact a.recover b.simple (by omega)
  refine ⟨Q,⟨p,h⟩,?_⟩
  rintro A ⟨a,ha⟩
  funext i
  exact Subset.antisymm (recov p a h ha i) (recov a p ha h i)

@[simp] lemma away_lift (w : X) (A : Board (Other w) (Other w)) : away (liftOff w A) w = A := by
  funext i
  ext j
  rw [away_mem,lift_old]

structure AwayPlane (q : ℤ) (w : X) (Q : Board X X) : Prop where
  simple : Simple Q
  isolated : Q w = ∅
  polar : Polar q (away Q w)
  cap : marks Q ≤ target q
  deg : ∀ i, i ≠ w → q ≤ (#(Q i) : ℤ)
  maxdeg : ∀ i, i ≠ w → (#(Q i) : ℤ) ≤ q+1
  diameter : ∀ i, i ≠ w → ∀ j, j ≠ w → i ≠ j → j ∉ Q i → (Q i ∩ Q j).Nonempty

namespace AwayPlane
variable {Q : Board X X} {w : X} (p : AwayPlane q w Q)
include p
lemma not_at (i : X) : w ∉ Q i := by
  intro hm
  have he := p.simple.flip hm
  rw [p.isolated] at he
  exact notMem_empty i he

lemma rich {i j : X} (hi : i ≠ w) (hj : j ≠ w) (hne : i ≠ j) (hn : j ∉ Q i) :
    q-1 ≤ paths Q i j := by
  have g := p.simple
  have hd := p.deg j hj
  have hh : (#(miss Q i ∩ Q j) : ℤ) ≤ 1 := by
    have hs : miss Q i ∩ Q j ⊆ Q i ∩ Q j := by
      intro z hz
      obtain ⟨hm,hz⟩ := mem_inter.mp hz
      obtain ⟨hnz,he⟩ := mem_miss.mp hm
      have hw : z ≠ w := fun e => p.not_at j (e ▸ hz)
      refine mem_inter.mpr ⟨?_,hz⟩
      by_contra he'
      exact (ne_empty_iff_nonempty.mpr (p.diameter i hi z hw hnz.symm he')) he
    exact_mod_cast (card_le_card hs).trans (g.free i j hne)
  rw [paths_eq g.free hn,g.sym,sym_r g.sym]
  omega
end AwayPlane

theorem lift_enlarge (g : Simple G) (r : Arith q) {w : X} (hi : G w = ∅)
    {A : Board (Other w) (Other w)} (p : Polar q A) (en : Enlarge (away G w) A) :
    ∃ Q, AwayPlane q w Q ∧ Enlarge G Q := by
  let Q := liftOff w A
  have hsub : Enlarge G Q := by
    intro i x hx
    have h₁ : i ≠ w := by intro h; rw [h,hi] at hx; exact notMem_empty x hx
    have h₂ : x ≠ w := by
      intro h
      have := g.flip hx
      rw [h,hi] at this
      exact notMem_empty i this
    exact lift_mem.mpr ⟨h₁,h₂,en ⟨i,h₁⟩ (away_mem.mpr hx)⟩
  refine ⟨Q,⟨lift_simple p.simple,lift_self _ _,by rw [away_lift]; exact p,?_,?_,?_,?_⟩,hsub⟩
  · exact (lift_count w A).le.trans (p.cap r)
  · intro i hn
    have he := p.min_deg ⟨i,hn⟩
    simp only [Q,liftOff,dite_eq_left hn,card_image_of_injective _ Subtype.val_injective]
    exact he
  · intro i hn
    obtain ⟨B,l,hr⟩ := p.matrix
    have ht := card_le_card (l.en ⟨i,hn⟩)
    have hb := hr.1 ⟨i,hn⟩
    simp only [Q,liftOff,dite_eq_left hn,card_image_of_injective _ Subtype.val_injective]
    unfold f at hb
    omega
  · intro i hi j hj he hn
    have hn' : (⟨j,hj⟩ : Other w) ∉ A ⟨i,hi⟩ :=
      fun h => hn (lift_mem.mpr ⟨hi,hj,h⟩)
    obtain ⟨z,hz⟩ := p.diameter (fun e => he (congrArg Subtype.val e)) hn'
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    exact ⟨z.val,mem_inter.mpr ⟨lift_mem.mpr ⟨hi,z.property,h₁⟩,
      lift_mem.mpr ⟨hj,z.property,h₂⟩⟩⟩

theorem lift_stability (g : Simple G) (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1+1)
    {w : X} (hi : G w = ∅) (hm : 4*(target q - marks G) ≤ q) :
    ∃ Q, AwayPlane q w Q ∧ Enlarge G Q := by
  have hh := g.away_graph w
  have ht : marks (away G w) = marks G := by rw [away_count,mute_id g hi]
  obtain ⟨A,p,en⟩ := base_stability hh r (by rw [card_other,sz]; omega) (by rw [ht]; exact hm)
  exact lift_enlarge g r hi p en


end
end HMY
