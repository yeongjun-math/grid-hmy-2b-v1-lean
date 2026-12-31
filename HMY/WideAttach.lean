module

public import HMY.LinearCharge
public import HMY.PlaneRange
public import HMY.Supersaturation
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

lemma Window.tiny (d : Window q w t) : 10^20*t ≤ q := by
  have h1 : w^1 ≤ w^8 := pow_le_pow_right₀ d.wp (by decide)
  rw [pow_one] at h1
  have : 10^20 ≤ w^8 := by have := d.base; omega
  have ht := mul_le_mul_of_nonneg_right this d.nonneg
  linarith only [ht,d.inRange,d.qp]

lemma Window.quadratic (d : Window q w t) (hm : 2*(copies H:ℤ) ≤ t*(t+1)) :
    10^15 * (copies H:ℤ) ≤ q^2 ∧ (copies H:ℤ) ≤ t*q := by
  have h1 := d.tiny
  have hp := d.nonneg
  have hq := d.qp
  have hl : t+1 ≤ 2*q := by omega
  have hx : (copies H:ℤ) ≤ t*q := by
    linarith only [hm,mul_le_mul_of_nonneg_left hl hp]
  exact ⟨by linarith only [hx,mul_le_mul_of_nonneg_right h1 hq.le,sq_nonneg q],hx⟩

lemma wide_scalar {D s M : ℤ} (hq : 10^20 ≤ q)
    (h1 : 2 ≤ s) (h2 : 0 ≤ D) (hg : q ≤ (2*D)^2)
    (hm : 10^15*M ≤ q^2) (hc : 1000 ≤ s+D → (s+D)^2 ≤ 8*M) :
    10000 ≤ D ∧ 400*(s+D) ≤ D^2 := by
  have hd : 10000 ≤ D := by
    by_contra! hh
    have := sq_le_sq' (by omega : -(20000:ℤ) ≤ 2*D) (by omega : 2*D ≤ 20000)
    omega
  have ht := hc (by omega)
  have hl : 10^6*(s+D) ≤ q := by
    apply Removal.cs_root (by omega : 0 ≤ q)
    linarith only [ht,hm,sq_nonneg q]
  exact ⟨hd,by linarith only [hg,hl,hq]⟩

/-- The target depends on the number of edges of the attachment,
including the correction for hosts with more than q+1 absolute points. -/
theorem wide_attachment (r : Arith q) (g : Plain H) (p : AwayPlane q u Q)
    (e : Enlarge (mute H u) Q) {s : ℤ} (hs : 2 ≤ s)
    (hh : marks H = target q + 2*s) (hm : 10^15*(copies H:ℤ) ≤ q^2) :
    pairs (s-1) ≤ 2*(copies H:ℤ) ∧
    (2*(copies H:ℤ) ≤ pairs (s-1) → marks Q = target q) := by
  have hq := r.large.base
  have he : marks (away Q u) = marks Q := by rw [away_count,mute_id p.simple p.isolated]
  obtain ⟨B,d⟩ := PlaneData.ofPolar p.polar r
  by_cases h : marks Q = target q
  · obtain ⟨a,ha⟩ := attach_away g p e (by omega : marks H-marks Q=2*s)
    rw [ha]
    exact ⟨sharp_attachment d (he.trans h) a hs,fun _ => h⟩
  obtain ⟨m,h1⟩ := g.even_marks
  obtain ⟨n,h2⟩ := p.simple.plain.even_marks
  let D := m-n-s
  have hd : target q-marks Q=2*D := by unfold D; omega
  have hp : 0 ≤ D := by have := p.cap; omega
  have hg := d.gap (by rwa [he])
  rw [he,hd] at hg
  obtain ⟨a,ha⟩ := attach_away g p e (by omega : marks H-marks Q=2*(s+D))
  have hdiam : DiamTwo (away Q u) := fun _ _ hi hn => p.polar.diameter hi hn
  have hc (hs' : 1000 ≤ s+D) : (s+D)^2 ≤ 8*(copies H:ℤ) := by
    have := coarse_attachment hdiam a hs'
    omega
  obtain ⟨hl,ht⟩ := wide_scalar (by omega : 10^20 ≤ q) hs hp hg hm hc
  have hl' := linear_attachment hdiam a hl (by omega) ht
  have ht' : pairs (s-1) < 2*(copies H:ℤ) := by
    unfold pairs
    linarith only [ha,hl',hs,mul_nonneg hp (by omega : 0 ≤ s)]
  exact ⟨ht'.le,fun h => (ht'.not_ge h).elim⟩


end
end HMY
