module

public import HMY.SharpThreshold

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

lemma cheap_erase (g : Simple G) (hq : 10 ≤ q) (sz : (Fintype.card X:ℤ) = q^2+q+2)
    (hm : target q+6 ≤ marks G) : ∃ w, target q - 2*q+6 ≤ marks (mute G w) := by
  have hn : (univ : Finset X).Nonempty := by
    apply card_pos.mp
    rw [card_univ]
    have := sq_nonneg q
    omega
  obtain ⟨w,_,hw⟩ := exists_min_image univ (fun i => #(G i)) hn
  refine ⟨w,?_⟩
  rw [mute_count g]
  by_cases he : (#(G w):ℤ) ≤ q
  · omega
  have ht := isum_lo (s := univ) (a := (#(G w):ℤ)) (w := fun i => (#(G i):ℤ))
    (fun i hi => Int.ofNat_le.mpr (hw i hi))
  rw [card_univ,sz,← marks] at ht
  have hh := mul_le_mul_of_nonneg_left (show q+1 ≤ (#(G w):ℤ) by omega)
    (show 0 ≤ q^2+q by positivity)
  unfold target
  linarith

/-- The reduction suggested in the original discussion of Conjecture 10.2.
The final reduction uses the sharp stability threshold and the attachment inequality. -/
theorem via_stability (r : Arith q) (sz : (Fintype.card X:ℤ) = q^2+q+2)
    (g : Simple G) : marks G ≤ target q+4 := by
  by_contra! he
  have hq := r.large.base
  obtain ⟨m,hm⟩ := marks_even g
  have ht : ∃ s : ℤ, target q = 2*s := by
    obtain ⟨t,et⟩ := r.even
    refine ⟨t*(q+1)^2,?_⟩
    unfold target
    rw [et]
    ring
  obtain ⟨s,hs⟩ := ht
  obtain ⟨w,hc⟩ := cheap_erase g (by omega : 10 ≤ q) sz (by omega)
  have a := g.muted w
  have hi : mute G w w = ∅ := mute_self _ _
  have h1 := a.away_graph w
  have h2 : marks (away (mute G w) w) = marks (mute G w) := by rw [away_count,mute_id a hi]
  obtain ⟨B,p,en⟩ := sharp_polar h1 r (by rw [card_other,sz]; omega) (by omega)
  obtain ⟨Q,d,hQ⟩ := lift_enlarge a r hi p en
  have := attachment d g hQ
  have := d.cap
  omega

end
end HMY
