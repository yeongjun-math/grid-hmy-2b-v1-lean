module

public import HMY.SplitBelow
public import HMY.Reinsert
public import HMY.Separate
public import HMY.ThreeLinear
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q : Board X X}

lemma close_best (h : Simple H) :
    ∃ G, Simple G ∧ Exchange G ∧ 101*loss H G ≤ loss G H := by
  obtain ⟨G,g,hm⟩ := best_graph H h (fun A => 51*marks A - 50*dist H A)
  refine ⟨G,g,?_,?_⟩
  · intro A a
    have he := hm A a
    have ht := dist_tri H G A
    have hd := marks_diff A G
    unfold dist at *
    omega
  · have he := hm H h
    rw [dist_self,dist] at he
    have := marks_diff H G
    omega

lemma high_plane (h : Simple H) (r : Arith q) (sz : (Fintype.card X:ℤ) = q^2+q+1)
    (hm : target q - 2*q + 6 ≤ marks H) (dm : ∀ x, q < 5*(#(H x):ℤ)) :
    ∃ Q, Polar q Q ∧ Enlarge H Q := by
  obtain ⟨G,g,ex,hl⟩ := close_best h
  have hq := r.large.base
  have hd := marks_diff H G
  have h0 := loss_nn H G
  have he : target q - 2*q + 6 ≤ marks G := by omega
  have ha := max_plane g r sz
  have hs : 50*loss H G ≤ q := by omega
  have dg (x : X) : q < 10*(#(G x):ℤ) := by
    have := dm x
    have := private_loss H G x
    have := card_le_card (show commonBoard H G x ⊆ G x from inter_subset_right)
    omega
  have hv : (Fintype.card X:ℤ) = q^2+q+1+0 := by omega
  have := def_identity G hv
  rcases wider_structure g ex r.large hv (by decide) (by decide) (by omega) dg with
    ⟨i,j,S,T,t⟩|⟨B,I,b,d⟩
  · have := split_below g r sz (by omega) dg t
    omega
  have p := d.rank_zero b r he
  exact ⟨G,p,high_recover p h (by omega) dm hs (by omega)⟩

lemma low_plane (h : Simple H) (r : Arith q) (sz : (Fintype.card X:ℤ) = q^2+q+1)
    (hm : target q - 2*q + 6 ≤ marks H) {w : X} (hw : 5*(#(H w):ℤ) ≤ q) :
    ∃ Q, Polar q Q ∧ Enlarge H Q := by
  have he := mute_count h w
  obtain ⟨Q,p,en⟩ := punctured_stability (h.muted w) r sz (mute_self _ w) (by omega)
  obtain ⟨B,b⟩ := PlaneData.ofPolar p r
  have := p.cap r
  exact ⟨Q,p,reinsert h b en (by omega)⟩

theorem sharp_polar (h : Simple H) (r : Arith q) (sz : (Fintype.card X:ℤ) = q^2+q+1)
    (hm : target q - 2*q + 6 ≤ marks H) : ∃ Q, Polar q Q ∧ Enlarge H Q := by
  by_cases dm : ∀ x, q < 5*(#(H x):ℤ)
  · exact high_plane h r sz hm dm
  push Not at dm
  obtain ⟨x,hx⟩ := dm
  exact low_plane h r sz hm hx

/-- The threshold proposed following Conjecture 10.2, in the arithmetic range Arith.
The factor two in front of the edge count is included in marks. -/
theorem sharp_stability (h : Simple H) (r : Arith q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1)
    (hm : target q - 2*q + 6 ≤ marks H) : ∃! Q, Polar q Q ∧ Enlarge H Q := by
  obtain ⟨Q,p,e⟩ := sharp_polar h r sz hm
  have recov {A B : Board X X} (a : Polar q A) (b : Polar q B)
      (ha : Enlarge H A) (hb : Enlarge H B) : Enlarge B A := by
    have ht := loss_tri A H B
    have := marks_diff H A
    have := loss_enlarge ha
    have := loss_enlarge hb
    have := a.cap r
    exact a.recover_sharp b.simple (by omega)
  refine ⟨Q,⟨p,e⟩,?_⟩
  rintro A ⟨a,ha⟩
  funext i
  exact Subset.antisymm (recov p a e ha i) (recov a p ha e i)

end
end HMY
