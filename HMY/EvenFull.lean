module

public import HMY.FullInterval
public import HMY.EvenStability
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

set_option exponentiation.threshold 10000

/-- No conditions on q other than parity and a single absolute lower bound. -/
theorem even_full_classification :
    ∃ m : ℤ, 10^1850 ≤ m ∧ ∀ {q : ℤ}, m ≤ q → 2 ∣ q → FullMinimum q := by
  obtain ⟨m,hm,hh⟩ := Full.uniform_removal
  obtain ⟨u,hu⟩ := eventually_large
  refine ⟨max u m,by omega,?_⟩
  intro q hq heven V _ _ G t g sz he hn ht
  have r := hu q (by omega)
  have hh' (hc : (copies G:ℤ) ≤ t*(q-1)) :
      (copies G:ℤ) = t*(q-1) ∧
      ∃ Q B, PlaneData q Q B ∧ marks Q = target q ∧ MatchOn G Q (loops B) := by
    have p := candidate_of g (by omega : 10^210 ≤ q) heven sz he hn ht hc
    obtain ⟨K,k,en,hl⟩ := hh (by omega) p
    obtain ⟨Q,pq,hk⟩ := even_stability k r heven sz (by omega)
    obtain ⟨B,dq⟩ := PlaneData.ofEven pq (by omega) heven
    have hv := loss_tri G K Q
    rw [loss_enlarge hk,← Removal.loss_marks en] at hv
    have a := wide_price pq.simple g (by omega) (pq.cap_even (by omega) heven) he (by omega) hc
      (fun _ _ hj hs => pq.rich (g.ne hj).symm hs)
    exact ⟨a.exactCount,Q,B,dq,a.full,a.matching dq g⟩
  refine ⟨?_,fun hc => (hh' hc.le).2,?_⟩
  · by_contra! hc
    exact hc.ne (hh' hc.le).1
  rintro ⟨Q,B,p,hQ,b⟩
  exact count_abs_matching p g (by omega : marks G - marks Q = 2*t) b


end
end HMY
