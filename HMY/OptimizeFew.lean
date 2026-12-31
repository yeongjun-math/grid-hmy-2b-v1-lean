module

public import HMY.WideAttach

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

variable {t w : ℤ}

lemma span_split (r : Arith q) (sz : (Fintype.card X:ℤ) = q^2+q+1+1)
    (c : Comparison q G G) {S T : Finset X}
    (a : SplitSets q G i u S T) (ht : #T ≤ #S) :
    ∃ Q, AwayPlane q u Q ∧ Enlarge (mute G u) Q ∧ 100*(#(G u):ℤ) ≤ 51*q := by
  have hq := r.large.base
  obtain ⟨Q,p,en⟩ := c.split_case r sz a ht
  refine ⟨Q,p,en,?_⟩
  have g := c.simple
  let M := merge G i u S T
  have hcost : 1000*(marks G - marks M) ≤ q := a.near_marks g (by omega)
  have h1 := c.high
  obtain ⟨R,b,em⟩ := lift_stability (a.simple g) r sz (a.isolated g) (by
    change 4*(target q - marks M) ≤ q; omega)
  have mt : merge G i u S T i = S ∪ T := star_new (core_i _ _ _)
  have hh := card_le_card (em i)
  rw [mt,card_union_of_disjoint a.dj] at hh
  have := b.maxdeg i a.ne
  have := a.costR
  omega

lemma optimal_cases (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (g : Simple G) (ex : Exchange G) (hm : 20*(target q + 2 - marks G) ≤ q) :
    (∃ B, Tight q 1 G B) ∨
      (∃ u Q, AwayPlane q u Q ∧ Enlarge (mute G u) Q ∧ 100*(#(G u):ℤ) ≤ 51*q) := by
  have hq := r.large.base
  have c : Comparison q G G := by
    refine ⟨g,g.plain,ex,hm,?_⟩
    intro A en i j hj hn
    rw [safe_of_enlarge en g.free hn hj]
    omega
  by_cases dm : ∀ i, q < 10*(#(G i):ℤ)
  · have ht : 20*deficit q G ≤ 41*q := by
      rw [deficit_eq,sz]; unfold target at hm; linarith
    have e := initial_bounds g.free g.sym (by omega) (by decide) (by decide) sz (by omega) dm
    have s := sparse_diagonal e r.large g ex
    rcases s.dichotomy with ⟨i,u,S,T,a⟩|hp
    · rcases le_total (#T) (#S) with ho|ho
      · exact Or.inr ⟨u,span_split r sz c a ho⟩
      · exact Or.inr ⟨i,span_split r sz c a.flip ho⟩
    exact Or.inl (s.tighten hp)
  push Not at dm
  obtain ⟨u,hu⟩ := dm
  obtain ⟨Q,p,en⟩ := c.low_case r sz hu
  exact Or.inr ⟨u,Q,p,en,by omega⟩

lemma optimized_small (r : Arith q) (d : Window q w t) (g : Plain H)
    (sz : (Fintype.card X:ℤ)=q^2+q+1+1) (he : marks H = target q+4+2*t)
    (hc : 2*(copies H:ℤ) ≤ t*(t+1)) :
    ∃ u Q, AwayPlane q u Q ∧ 4*loss Q H ≤ 5*q := by
  have hq := r.large.base
  have ht := d.nonneg
  obtain ⟨K,k,en,hl⟩ := d.removal (h:=1) g (by decide) (by decide) sz
    (by omega) (d.quadratic hc).2
  obtain ⟨G,a,ex,hg⟩ := score_best K k
  have he' := Removal.loss_marks en
  have hm : marks G ≤ target q+4 := upper r sz a
  have hb := dist_nn K G
  have hk := marks_diff G K
  have hx := loss_tri G K H
  rw [loss_enlarge en] at hx
  unfold dist at hg hb
  have hz := loss_nn K G
  have hd : 10^4 * loss G H ≤ q := by omega
  rcases optimal_cases r sz a ex (by omega) with ⟨B,b⟩|⟨u,Q,p,hp,hs⟩
  · have hc' := b.cap r
    have h1 := charge_host a g (r:=q-10^16-5)
      (fun i j hj hn => b.simple_rich (g.ne hj).symm hn)
    have h2 := marks_diff H G
    have h3 := loss_nn G H
    have h4 := d.fit
    have h5 : 2*(t+1) ≤ loss H G := by omega
    have h6 : q ≤ 2*(q-10^16-5)-loss G H := by omega
    have h7 := mul_le_mul h5 h6 (show 0 ≤ q by omega) (loss_nn H G)
    have h8 : 0 < (q-t)*(t+1) := mul_pos (by omega) (by omega)
    linarith only [h7,h8,h1,hc]
  · refine ⟨u,Q,p,?_⟩
    have h1 := loss_tri Q (mute G u) H
    have h2 := loss_tri (mute G u) G H
    rw [loss_enlarge (mute_en G u)] at h2
    have h3 := Removal.loss_marks hp
    rw [mute_count a] at h3
    have := p.cap
    omega


end
end HMY
