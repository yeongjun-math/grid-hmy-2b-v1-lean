module

public import HMY.WidePrice

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


set_option exponentiation.threshold 10000

/-- The statement includes the equality cases on all finite vertex types.
Only the construction of the upper example requires a field of order q. -/
def FullMinimum (q : ℤ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Board V V} {t : ℤ},
    Plain G → (Fintype.card V:ℤ)=q^2+q+1 → marks G = target q + 2*t →
    0 ≤ t → 2*t ≤ q →
      t*(q-1) ≤ (copies G:ℤ) ∧
      ((copies G:ℤ) = t*(q-1) ↔
        ∃ Q B, PlaneData q Q B ∧ marks Q = target q ∧ MatchOn G Q (loops B))

theorem full_classification :
    ∃ m : ℤ, 10^1850 ≤ m ∧ ∀ {q : ℤ}, m ≤ q → Arith q → FullMinimum q := by
  obtain ⟨m,hm,hh⟩ := Full.uniform_removal
  refine ⟨m,hm,?_⟩
  intro q hq r V _ _ G t g sz he hn ht
  have heven : 2 ∣ q := r.even
  have hh' (hc : (copies G:ℤ) ≤ t*(q-1)) :
      (copies G:ℤ) = t*(q-1) ∧
      ∃ Q B, PlaneData q Q B ∧ marks Q = target q ∧ MatchOn G Q (loops B) := by
    have p := candidate_of g (by omega : 10^210 ≤ q) heven sz he hn ht hc
    obtain ⟨K,k,en,hl⟩ := hh hq p
    obtain ⟨Q,pq,hk⟩ := base_stability k r sz (by omega)
    obtain ⟨B,dq⟩ := PlaneData.ofPolar pq r
    have hv := loss_tri G K Q
    rw [loss_enlarge hk,← Removal.loss_marks en] at hv
    have a := wide_price pq.simple g (by omega) (pq.cap r) he (by omega) hc
      (fun _ _ hj hs => pq.rich (g.ne hj).symm hs)
    exact ⟨a.exactCount,Q,B,dq,a.full,a.matching dq g⟩
  refine ⟨?_,fun hc => (hh' hc.le).2,?_⟩
  · by_contra! hc
    exact hc.ne (hh' hc.le).1
  rintro ⟨Q,B,p,hQ,b⟩
  exact count_abs_matching p g (by omega : marks G - marks Q = 2*t) b


end
end HMY
