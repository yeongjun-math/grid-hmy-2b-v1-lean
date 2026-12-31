module

public import HMY.AbsMatching
public import HMY.DeleteFew
public import HMY.Stability
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

/-- A sufficient (very small) absolute fraction. -/
structure Window (q w t : ℤ) : Prop where
  base : 10^150 ≤ w
  large : 10^30*w^12 ≤ q
  nonneg : 0 ≤ t
  inRange : 100*w^8*t ≤ q

variable {w t : ℤ}
namespace Window
variable (d : Window q w t)
include d
lemma wp : 1 ≤ w := by have := d.base; omega
lemma qp : 0 < q := by have := d.large; have : 1 ≤ w^12 := one_le_pow₀ d.wp; omega
lemma fit : 100*t ≤ q := by
  have := mul_le_mul_of_nonneg_right (show 1 ≤ w^8 from one_le_pow₀ d.wp) d.nonneg
  linarith only [this,d.inRange]
lemma removal (g : Plain G) (lo : -2 ≤ h) (hi : h ≤ 1)
    (sz : (Fintype.card X:ℤ) = q^2+q+1+h) (hm : target q - 2*q ≤ marks G)
    (few : (copies G:ℤ) ≤ t*q) : ∃ K, Simple K ∧ Enlarge K G ∧ 10^6*loss G K ≤ q := by
  apply delete_few d.base d.large g lo hi sz hm
  rw [full_count g]
  linarith only [mul_le_mul_of_nonneg_right d.inRange d.qp.le,
    mul_le_mul_of_nonneg_left few (by positivity : 0 ≤ w^8),sq_nonneg q]
end Window

lemma PlaneData.ofPolar (p : Polar q Q) (r : Arith q) :
    ∃ B, PlaneData q Q B := by
  obtain ⟨B,l,hr⟩ := p.matrix
  exact ⟨B,by have := r.large.base; omega,r.even,p.sz,l,hr⟩

lemma price_plane (r : Arith q) (g : Plain G) (p : Polar q Q)
    (hm : marks G = target q + 2*t) (ha : 10*loss G Q ≤ q)
    (hM : (copies G:ℤ) ≤ t*(q-1)) : Paid q (target q) t G Q := by
  refine price p.simple g (by have := r.large.base; omega) (p.cap r) hm ha hM ?_ ?_
  · intro i j hj hn
    have := p.rich (g.ne hj).symm hn
    omega
  · intro _ i j hj hn; exact p.rich (g.ne hj).symm hn

lemma price_puncture (r : Arith q) (g : Plain G) (p : PlaneData q Q B)
    (hu : G u = ∅) (hm : marks G = target q - 2*q + 2*t)
    (ha : 10*loss G (mute Q u) ≤ q) (hM : (copies G:ℤ) ≤ t*(q-1)) :
    u ∈ loops B ∧ marks Q = target q ∧ Paid q (target q - 2*q) t G (mute Q u) := by
  have hg := p.l.simple
  have hc := p.polar.cap r
  have hd := p.polar.min_deg u
  have ht := mute_count hg u
  have he (h : marks (mute Q u) = target q - 2*q) : u ∈ loops B ∧ marks Q = target q := by
    have hi := p.degree_point u
    split at hi
    · exact ⟨by assumption,by omega⟩
    · omega
  have away' {i j : X} (hj : j ∈ G i) : i ≠ u ∧ j ≠ u := by
    constructor
    · intro h; subst i; simp [hu] at hj
    · intro h; subst j; have h := g.flip hj; simp [hu] at h
  suffices a : Paid q (target q - 2*q) t G (mute Q u) from
    ⟨(he a.full).1,(he a.full).2,a⟩
  refine price (hg.muted u) g (by have := r.large.base; omega) (by omega) hm ha hM ?_ ?_
  · intro i j hj hn
    obtain ⟨h1,h2⟩ := away' hj
    exact p.punctured_rich h1 h2 (g.ne hj).symm (fun h => hn (mem_mute.mpr ⟨h,h1,h2⟩))
  · intro h i j hj hn
    obtain ⟨h1,h2⟩ := away' hj
    exact p.punctured_abs (he h).1 h1 h2 (g.ne hj).symm (fun h => hn (mem_mute.mpr ⟨h,h1,h2⟩))

/-- A linear initial interval of He--Ma--Yang, Question 10.5,
including the complete characterization at equality. -/
theorem plane_equality (r : Arith q) (d : Window q w t) (g : Plain G)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) (hm : marks G = target q + 2*t) :
    (copies G:ℤ) ≤ t*(q-1) ↔
      ∃ Q B, PlaneData q Q B ∧ marks Q = target q ∧ MatchOn G Q (loops B) := by
  constructor
  · intro hh
    have hq := r.large.base
    have ht := d.nonneg
    obtain ⟨K,k,en,hl⟩ := d.removal (h:=0) g (by decide) (by decide) (by omega)
      (by omega) (by linarith only [hh,ht])
    have he := Removal.loss_marks en
    obtain ⟨Q,p,hk⟩ := base_stability k r sz (by omega)
    obtain ⟨B,dq⟩ := PlaneData.ofPolar p r
    have hv := loss_tri G K Q
    rw [loss_enlarge hk] at hv
    have a := price_plane r g p hm (by omega) hh
    exact ⟨Q,B,dq,a.full,a.matching dq g⟩
  · rintro ⟨Q,B,p,hq,b⟩
    exact le_of_eq (count_abs_matching p g (by omega : marks G - marks Q = 2*t) b)

theorem plane_linear (r : Arith q) (d : Window q w t) (g : Plain G)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) (hm : marks G = target q + 2*t) :
    t*(q-1) ≤ (copies G:ℤ) := by
  by_contra! hh
  obtain ⟨Q,B,p,hq,b⟩ := (plane_equality r d g sz hm).mp hh.le
  exact hh.ne (count_abs_matching p g (by omega : marks G - marks Q = 2*t) b)


end
end HMY
