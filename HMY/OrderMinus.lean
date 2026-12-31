module

public import HMY.DefectCases

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- Work on the plane label set with one isolated point. -/
theorem punctured_stability (g : Simple G) (r : Arith q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) {w : X} (hw : G w = ∅)
    (hm : 5*(target q - marks G) ≤ 12*q) :
    ∃ Q, Polar q Q ∧ Enlarge G (mute Q w) := by
  obtain ⟨A,a,ex,sc⟩ := score_best (away G w) (g.away_graph w)
  have hq := r.large.base
  have ho : marks (away G w) = marks G := by rw [away_count,mute_id g hw]
  have hd := dist_nn (away G w) A
  have ha : 5*(target q - marks A) ≤ 12*q := by omega
  have hs : (Fintype.card (Other w):ℤ) = q^2+q+1+(-1) := by rw [card_other,sz]; omega
  have dm (i : Other w) : q < 10*(#(A i):ℤ) := by
    have he := order_minus_two (a.away_graph i) r.large (by rw [card_other,hs]; omega)
    rw [away_count,mute_count a] at he
    omega
  have ht := def_identity A hs
  rcases wider_structure a ex r.large hs (by decide) (by decide) (by omega) dm with
    ⟨i,j,S,T,t⟩|⟨B,I,b,d⟩
  · have he := order_minus_two ((t.simple a).away_graph j) r.large (by
      rw [card_other,hs]; omega)
    have := merged_count a t (by omega)
    omega
  obtain ⟨_,C,hf,hsy,hr,he⟩ := d.complete b (by decide)
  have hc : Fintype.card I = 1 := by rw [Fintype.card_coe]; exact d.rank_one b r ha
  obtain ⟨Q,p,en⟩ := return_model a sz hc hf hsy hr he
  have hc' := p.puncture_cap r w
  have he' := marks_mono en
  rw [lift_count] at he'
  have h1 : loss (liftOff w A) G = loss A (away G w) := by
    rw [← lift_loss w A, lift_away,mute_id g hw]
  have h2 := marks_diff A (away G w)
  unfold dist at sc
  have h3 := loss_tri (mute Q w) (liftOff w A) G
  have h4 := marks_diff (mute Q w) (liftOff w A)
  rw [lift_count,loss_enlarge en] at h4
  exact ⟨Q,p,p.puncture_recover g hw (by omega)⟩

theorem punctured_max (g : Simple G) (r : Arith q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) {w : X} (hw : G w = ∅) :
    marks G ≤ target q-2*q := by
  have hq := r.large.base
  by_contra! he
  obtain ⟨Q,p,h⟩ := punctured_stability g r sz hw (by omega)
  exact he.not_ge ((marks_mono h).trans (p.puncture_cap r _))

lemma add_empty_simple (g : Simple G) : Simple (addPoint G ∅) := by
  have hp : Packing G ∅ := fun x h => False.elim (notMem_empty _ h)
  refine ⟨point_sym g.sym _,?_,point_free g.free g.sym hp⟩
  rintro (_|x)
  · exact point_nn
  · exact fun h => g.diag _ (point_ss.mp h)

@[simp] lemma add_isolated (G : Board X X) : addPoint G ∅ none = ∅ := by simp [addPoint]

@[simp] lemma add_isolated_marks (G : Board X X) : marks (addPoint G ∅) = marks G := by
  have he := def_new 0 G ∅
  rw [deficit_eq,deficit_eq,Fintype.card_option,Nat.cast_add,Nat.cast_one,card_empty] at he
  omega

theorem order_minus_one (g : Simple G) (r : Arith q)
    (sz : (Fintype.card X:ℤ) = q^2+q) : marks G ≤ target q-2*q := by
  have hsz : (Fintype.card (Option X):ℤ) = q^2+q+1 := by
    rw [Fintype.card_option,Nat.cast_add,sz]; omega
  have ht := punctured_max (add_empty_simple g) r hsz (add_isolated G)
  rwa [add_isolated_marks] at ht

end
end HMY
