module

public import HMY.RemovalScale

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

/-- States with enough slack for all substeps. -/
def Room (q h : ℤ) (G : Board X X) : Prop :=
  Plain G ∧ ∀ A, Plain A → Enlarge A G → 10^14 * loss G A ≤ q → Dense q h A ∧ Gap q A

/-- Each nonzero row sees at most one member of J, and every
neighbor outside J has positive deficit at most 2 m w^10. -/
structure Prepared (q h m w : ℤ) (G : Board X X) (J : Finset X) : Prop extends Dense q h G where
  scale : Phase q m w
  bounded : (#(squares G):ℤ) ≤ (m*w^8)^2
  gap : Gap q G
  light : Light q G
  thin : ∀ i, #(G i ∩ J) ≤ 1
  cap : ∀ i ∉ J, posW q G i ≤ 2*(m*w^10)

lemma prepare (d : Phase q m w) (b : Room q h G) (hs : w^8*(#(squares G):ℤ) ≤ q^2) :
    ∃ A J, Prepared q h m w A J ∧ Enlarge A G ∧ loss G A ≤ 10^16*(m*w^10) := by
  have hw := d.wp
  have hm := d.mpos
  have hq := d.qp
  obtain ⟨B,g,en,lt,hc⟩ := lighten b.1 q (by omega)
  have h0 := d.norm hs
  have he := d.lighten_cost (hc.trans (mul_le_mul_of_nonneg_left h0 (by norm_num)))
  have h5 := d.power (i:=5) (j:=10) (by decide)
  have hq' := d.small (i:=10) (by decide)
  have hb := (b.2 B g en (by omega)).1
  let J := univ.filter fun i => m*w^10 < posW q B i
  have hn : (#J:ℤ) ≤ 10000*w^2 := by
    apply d.at_scale
    exact (cost_of_set (pos_nn q B) (fun i hi => le_of_lt (mem_filter.mp hi).2)).trans hb.positive
  let A := cull B (collision B J)
  have ga : Plain A := cull_plain g _
  have ea : Enlarge A B := cull_sub B _
  have et := ea.trans en
  have ht := d.touch_cost (Int.natCast_nonneg _) hn
  have hh := toll_bound g (by positivity : 0 ≤ m*w^8)
    ((Int.ofNat_le.mpr (card_le_card (square_sub en))).trans h0) J
  have ha : loss G A ≤ 10^16*(m*w^10) := by
    have ha1 : loss B A ≤ 2*marks (collision B J) := cull_cost B _
    have ha2 := collision_cost B J
    have ha3 := loss_tri G B A
    have ha4 : 0 ≤ m*w^10 := by positivity
    omega
  obtain ⟨hqA,hgA⟩ := b.2 A ga et (by omega)
  refine ⟨A,J,⟨hqA,d,(Int.ofNat_le.mpr (card_le_card (square_sub et))).trans h0,hgA,
    lt.sub ea,collision_once B J,?_⟩,et,ha⟩
  intro i hi
  have hk : posW q B i ≤ m*w^10 := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hv : (#(B i):ℤ) ≤ #(A i) + (#J:ℤ) := collision_row _ _ _ hi
  have hf := d.fits
  unfold posW f at *
  omega

namespace Prepared
variable {J : Finset X} (a : Prepared q h m w G J)
include a
lemma partial_sum (i : X) :
    10^11 * (∑ x ∈ G i ∩ J, posW q G x) ≤ 10^11*(q+1)-q := by
  have hq := a.hq
  rw [mul_sum]
  have he (x : X) (hx : x ∈ G i ∩ J) : 10^11 * posW q G x ≤ 10^11*(q+1)-q := by
    have hb := a.gap x (ne_empty_of_mem (a.toPlain.flip (mem_inter.mp hx).1))
    unfold posW f
    omega
  have hh := a.thin i
  refine (isum_hi he).trans ?_
  simpa using mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hh) (show 0 ≤ 10^11*(q+1)-q by omega)
end Prepared


end Removal

end
end HMY
