module

public import HMY.OptimizeFew

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

/-- Keep the full star of u and exactly those old edges belonging to Q. -/
def keepStar (H Q : Board X X) (u : X) : Board X X := fun i =>
  (H i).filter fun j => i=u ∨ j=u ∨ j ∈ Q i

@[simp] lemma in_keepStar : j ∈ keepStar H Q u i ↔ j ∈ H i ∧ (i=u ∨ j=u ∨ j ∈ Q i) :=
  mem_filter

lemma keep_plain (h : Plain H) (g : Plain Q) (u : X) : Plain (keepStar H Q u) := by
  refine ⟨sym_of_mem ?_,fun i hi => h.diag _ (in_keepStar.mp hi).1⟩
  intro i j hj
  obtain ⟨hj,hh⟩ := in_keepStar.mp hj
  apply in_keepStar.mpr
  refine ⟨h.flip hj,?_⟩
  rcases hh with h1|h2|h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (g.flip h3))

lemma keep_host (H Q : Board X X) (u : X) : Enlarge (mute (keepStar H Q u) u) Q := by
  intro i j h
  obtain ⟨h,hi,hj⟩ := mem_mute.mp h
  exact ((in_keepStar.mp h).2.resolve_left hi).resolve_left hj

lemma keep_pay (h : Plain H) (p : AwayPlane q u Q) (hq : 100 ≤ q)
    (hl : 4*loss Q H ≤ 5*q) :
    ∃ L, Plain L ∧ Enlarge L H ∧ Enlarge (mute L u) Q ∧
      (marks H-marks L)*q ≤ 8*((copies H:ℤ)-copies L) := by
  let L := keepStar H Q u
  let A := commonBoard Q H
  have a : Plain A := common_plain p.simple.plain h
  have l : Plain L := keep_plain h p.simple.plain u
  have e1 : Enlarge A Q := fun _ => inter_subset_left
  have e2 : Enlarge A L := fun _ _ hj => in_keepStar.mpr
    ⟨(mem_inter.mp hj).2,Or.inr (Or.inr (mem_inter.mp hj).1)⟩
  have e3 : Enlarge L H := fun _ => filter_subset _ _
  have hx (i j : X) (hj : j ∈ H i) (hn : j ∉ L i) : q ≤ 4*paths L i j := by
    have hi : ¬(i=u ∨ j=u ∨ j ∈ Q i) := fun h => hn (in_keepStar.mpr ⟨hj,h⟩)
    simp only [not_or] at hi
    have hp := p.rich hi.1 hi.2.1 (h.ne hj).symm hi.2.2
    have hm := path_half p.simple a e1 (h.ne hj).symm hi.2.2
    have hh : marks Q-marks A = loss Q H := common_loss _ _
    have := path_mono a l e2 i j
    omega
  refine ⟨L,l,e3,keep_host _ _ _,?_⟩
  rw [Removal.loss_marks e3]
  exact charge_added h l e3 (by decide) hx

lemma payoff {t a M m : ℤ} (hq : 100 ≤ q) (ht : 0 ≤ t) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hl : 100*t ≤ q) (hc : 2*M ≤ t*(t+1)) (hp : (2*a)*q ≤ 8*(M-m))
    (lower : a ≤ t → pairs (t-a+1) ≤ 2*m) :
    a=0 ∧ M=m ∧ 2*M=t*(t+1) := by
  have h1 : a ≤ t := by
    by_contra! h
    have hx : 0 < (q-2*t)*(t+1) := mul_pos (by omega) (by omega)
    have hy := mul_le_mul_of_nonneg_right (show t+1 ≤ a by omega) (by omega : 0 ≤ q)
    linarith only [hx,hy,hc,hp,hm]
  have h2 := lower h1
  unfold pairs at h2
  have hz : a=0 := by
    by_contra h
    have hx : 0 < (q-4*t-2)*a := mul_pos (by omega) (by omega)
    linarith only [hx,h2,hc,hp,sq_nonneg a]
  subst a
  refine ⟨rfl,?_,?_⟩ <;> linarith only [hc,hp,h2]

variable {t w : ℤ}

/-- At or below the predicted count, all excess edges must be confined
to an attachment, and the host has the minimum number of absolute points. -/
theorem extra_equality (r : Arith q) (d : Window q w t) (h : Plain H)
    (sz : (Fintype.card X:ℤ)=q^2+q+2) (he : marks H=target q+4+2*t)
    (hc : 2*(copies H:ℤ) ≤ t*(t+1)) :
    2*(copies H:ℤ) = t*(t+1) ∧
      ∃ u Q, AwayPlane q u Q ∧ Enlarge (mute H u) Q ∧ marks Q=target q := by
  have hq := r.large.base
  obtain ⟨u,Q,p,hp⟩ := optimized_small r d h (by omega) he hc
  obtain ⟨L,l,en,host,hl⟩ := keep_pay h p (by omega) hp
  obtain ⟨k,hk⟩ := h.even_marks
  obtain ⟨j,hj⟩ := l.even_marks
  let a := k-j
  have ha : marks H-marks L=2*a := by unfold a; omega
  have ha' : 0 ≤ a := by have := marks_mono en; omega
  have mt : 10^15*(copies L:ℤ) ≤ q^2 :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (copies_mono en))
      (by norm_num : (0:ℤ) ≤ 10^15)).trans (d.quadratic hc).1
  have pay (ht : a ≤ t) : pairs (t-a+1) ≤ 2*(copies L:ℤ) := by
    have hm : marks L = target q + 2*(t-a+2) := by omega
    have hs := (wide_attachment r l p host (by omega) hm mt).1
    rwa [show t-a+2-1=t-a+1 by omega] at hs
  rw [ha] at hl
  obtain ⟨hz,_,hh⟩ := payoff (by omega : 100 ≤ q) d.nonneg ha' (Int.natCast_nonneg _)
    d.fit hc hl pay
  have hd := Removal.loss_marks en
  have eq : H=L := by
    have hh := enlarge_zero (by omega : loss H L=0)
    exact funext fun i => Subset.antisymm (hh i) (en i)
  subst L
  refine ⟨hh,u,Q,p,host,?_⟩
  apply (wide_attachment r h p host (s:=t+2) (by have := d.nonneg; omega) (by omega) mt).2
  rw [hh,pairs]
  exact le_of_eq (by ring)

/-- The exact quadratic lower bound at a linear surplus. -/
theorem extra_linear (r : Arith q) (d : Window q w t) (h : Plain H)
    (sz : (Fintype.card X:ℤ) = q^2+q+2) (he : marks H = target q+4+2*t) :
    t*(t+1) ≤ 2*(copies H:ℤ) := by
  by_contra! hh
  exact hh.ne (extra_equality r d h sz he hh.le).1


end
end HMY
