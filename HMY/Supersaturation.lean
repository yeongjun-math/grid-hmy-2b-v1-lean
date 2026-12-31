module

public import HMY.NearGraph
public import HMY.OldLabels
public import HMY.Coarse
public import HMY.SharpAttachment
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {H Q : Board X X} {w : X} {t : ℕ}

/-- An attachment with very few squares and at least E edges must have a
minimal-absolute-point polarity host. -/
theorem minimal_host (r : Arith q) (h : Plain H) (p : AwayPlane q w Q)
    (en : Enlarge (mute H w) Q) (hm : target q ≤ marks H)
    (few : 40*(copies H:ℤ) ≤ q) :
    marks Q = target q := by
  have hq := r.large.base
  have hp := p.polar
  have he : marks (away Q w) = marks Q := by rw [away_count,mute_id p.simple p.isolated]
  obtain ⟨B,l,hr⟩ := hp.matrix
  have a : PlaneData q (away Q w) B := ⟨by omega,r.even,hp.sz,l,hr⟩
  by_contra hn
  have hg := a.gap (by rwa [he])
  rw [he] at hg
  have hc := p.cap
  obtain ⟨m,hm'⟩ := h.even_marks
  obtain ⟨k,hk⟩ := p.simple.plain.even_marks
  have hs : 1000 ≤ m-k := by
    by_contra! hh
    have hz : (target q - marks Q)^2 ≤ 2000^2 := by
      nlinarith [show target q - marks Q ≤ 2000 by omega]
    omega
  obtain ⟨u,hv⟩ := attach_away h p en (show marks H - marks Q = 2*(m-k) by omega)
  have hd : DiamTwo (away Q w) := fun _ _ he hh => hp.diameter he hh
  have hu := coarse_attachment hd u hs
  have hmul : (target q - marks Q)^2 ≤ (2*(m-k))^2 := by
    exact pow_le_pow_left₀ (by omega) (by omega) _
  nlinarith

theorem few_sharp (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+2) (h : Plain H)
    (hm : marks H = q*(q+1)^2+4+2*(t:ℤ)) (few : 40*(copies H:ℤ) ≤ q) :
    (t+1).choose 2 ≤ copies H := by
  have hq := r.large.base
  change marks H = target q+4+2*(t:ℤ) at hm
  rcases near_host h r (by omega) (by omega) few with ⟨⟨w,Q,p,en⟩,_⟩|⟨_,he⟩
  · have he := minimal_host r h p en (by omega) few
    obtain ⟨u,hc⟩ := attach_away h p en (show marks H-marks Q=2*((t:ℤ)+2) by omega)
    obtain ⟨B,l,hr⟩ := p.polar.matrix
    have a : PlaneData q (away Q w) B := ⟨by omega,r.even,p.polar.sz,l,hr⟩
    have ht := sharp_attachment a (by rw [away_count,mute_id p.simple p.isolated,he]) u (by omega)
    rw [show (t:ℤ)+2-1=((t+1:ℕ):ℤ) by omega,pairs_nat] at ht
    omega
  · omega

/-- Explicit constant in the lower bound. The first alternative means
at least q/40 *unoriented* copies of a four-cycle. -/
theorem supersaturation (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+2) (h : Plain H)
    (hm : marks H = q*(q+1)^2+4+2*(t:ℤ)) :
    q ≤ 40*(copies H:ℤ) ∨ (t+1).choose 2 ≤ copies H := by
  rcases le_total q (40*(copies H:ℤ)) with h1|h1
  · exact Or.inl h1
  exact Or.inr (few_sharp r sz h hm h1)

theorem quadratic (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+2) (h : Plain H)
    (hm : marks H = q*(q+1)^2+4+2*(t:ℤ)) (ht : 40*(((t+1).choose 2):ℤ) ≤ q) :
    (t+1).choose 2 ≤ copies H := by
  rcases supersaturation r sz h hm with he|he <;> omega


end
end HMY
