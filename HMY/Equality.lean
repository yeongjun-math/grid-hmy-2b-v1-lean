module

public import HMY.StrongTrace
public import HMY.Host
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {H : Board X X}

lemma split_at_equality (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (g : Simple G) (ex : Exchange G) (hm : target q+4 ≤ marks G)
    (dm : ∀ i, q < 10*(#(G i):ℤ)) :
    ∃ i w S T, SplitSets q G i w S T := by
  have hq := r.large.base
  have ht : deficit q G ≤ 2*q-2 := by
    rw [deficit_eq,sz]
    unfold target at hm
    linarith
  have hbar (hs : (Fintype.card (Option X) : ℤ) = q^2+q+1+2)
      (C : Board (Option X) (Option X)) (hc : Free C) (hd : dual C=C) (hr : Regular q C) :
      deficit q G - q + 1 < (#(loops C):ℤ) := by
    have := strong_trace r.sides (by omega) hs C hc hd hr
    omega
  exact (structural_from_trace g ex r sz (by decide) (by decide) ht dm hbar).resolve_right
    (fun h => (by decide : (1:ℤ) ≠ 0) h.1)

lemma self_comparison (g : Simple G) (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (hm : target q+4 ≤ marks G) : Comparison q G G := by
  have hq := r.large.base
  refine ⟨g,g.plain,?_,by omega,?_⟩
  · intro B hB
    have hb : marks B ≤ target q+4 := upper r sz hB
    have := loss_nn G B
    have := marks_diff B G
    omega
  · intro A en x y hy hn
    rw [safe_of_enlarge en g.free hn hy]
    omega

theorem extremal_host (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (g : Simple G) (hm : marks G = target q+4) :
    ∃ w Q, AwayPlane q w Q ∧ Enlarge (mute G w) Q ∧ marks Q = target q := by
  have c := self_comparison g r sz hm.ge
  have hv : ∃ w Q, AwayPlane q w Q ∧ Enlarge (mute G w) Q := by
    by_cases dm : ∀ x, q < 10*(#(G x):ℤ)
    · obtain ⟨i,w,S,T,a⟩ := split_at_equality r sz g c.ex hm.ge dm
      rcases le_total (#T) (#S) with order|order
      · exact ⟨w,c.split_case r sz a order⟩
      · exact ⟨i,c.split_case r sz a.flip order⟩
    · push Not at dm
      obtain ⟨w,hw⟩ := dm
      exact ⟨w,c.low_case r sz hw⟩
  obtain ⟨w,Q,p,en⟩ := hv
  have := attachment p g en
  have := p.cap
  exact ⟨w,Q,p,en,by omega⟩

/-- An extremal graph can be obtained by deleting old edges and attaching a
new point to a polarity graph with exactly q+1 absolute points. -/
theorem extremal_deletion (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+2)
    (g : Simple G) (hm : marks G = q*(q+1)^2+4) :
    ∃ w : X, ∃ Q C : Board (Other w) (Other w), Looped Q C ∧ Regular q C ∧
      (#(loops C):ℤ) = q+1 ∧ marks Q = q*(q+1)^2 ∧ Enlarge (away G w) Q := by
  obtain ⟨w,P,p,en,he⟩ := extremal_host r (by omega) g hm
  have hp := p.polar
  obtain ⟨C,l,hr⟩ := hp.matrix
  have hu : marks (away P w) = q*(q+1)^2 := by
    rw [away_count,mute_id p.simple p.isolated]
    exact he
  refine ⟨w,away P w,C,l,hr,?_,hu,?_⟩
  · have hd : deficit q C = 0 := sum_eq_zero fun i _ => hr.1 i
    rw [deficit_eq,hp.sz,l.loop_sum,hu] at hd
    linarith
  · intro i j h
    exact away_mem.mpr (en _ (mem_mute.mpr ⟨away_mem.mp h,i.property,j.property⟩))

lemma split_small (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (g : Simple G) (hm : 20*(target q + 2 - marks G) ≤ q)
    (dm : ∀ i, q < 10*(#(G i):ℤ)) {i w : X} {S T : Finset X}
    (a : SplitSets q G i w S T) :
    ∃ i, 2*(#(G i):ℤ) ≤ q+4 := by
  have hq := r.large.base
  by_contra! hn
  let M := merge G i w S T
  have m : Simple M := a.simple g
  have hcost : 1000 * (marks G - marks M) ≤ q := a.near_marks g (by omega)
  obtain ⟨Q,p,en⟩ := lift_stability m r sz (w := w) (a.isolated g) (by omega)
  have h1 := a.costL
  have h2 := a.costR
  have h3 := dm i
  have h4 := dm w
  have hc := p.cap
  have old : mute M i = core G i w := a.old g
  have ht : M i = S ∪ T := star_new (core_i _ _ _)
  have hs : (G i).erase w ⊆ Q i := by
    intro z hz
    obtain ⟨hzw,hz⟩ := mem_erase.mp hz
    exact recover_side g m p en a.ne old (Or.inl rfl) a.left
      (by rw [ht]; exact subset_union_left) (by omega) hz (g.ne hz) hzw
  have hu : (G w).erase i ⊆ Q i := by
    intro z hz
    obtain ⟨hzi,hz⟩ := mem_erase.mp hz
    exact recover_side g m p en a.ne old (Or.inr rfl) a.right
      (by rw [ht]; exact subset_union_right) (by omega) hz hzi (g.ne hz)
  have hsum := two_in hs hu
  have := (card_le_card (inter_subset_inter (erase_subset w (G i)) (erase_subset i (G w)))).trans
    (g.free i w a.ne)
  have := p.maxdeg i a.ne
  have hcut (x y : X) : #(G x) ≤ #((G x).erase y)+1 := by
    by_cases h : y ∈ G x
    · exact (card_erase_add_one h).symm.le
    · simp [h]
  have := hcut i w
  have := hcut w i
  have := hn w
  have := hn i
  omega


/-- At equality some vertex has degree at most q/2+2. -/
theorem small_copy (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (g : Simple G) (hm : target q+4 ≤ marks G) :
    ∃ i, 2*(#(G i):ℤ) ≤ q+4 := by
  have hq := r.large.base
  have c := self_comparison g r sz hm
  by_cases dm : ∀ x, q < 10*(#(G x):ℤ)
  · obtain ⟨i,w,S,T,a⟩ := split_at_equality r sz g c.ex hm dm
    exact split_small r sz g c.high dm a
  · push Not at dm
    obtain ⟨x,hx⟩ := dm
    exact ⟨x,by omega⟩

end
end HMY
