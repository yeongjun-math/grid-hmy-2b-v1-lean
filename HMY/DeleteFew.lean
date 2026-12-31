module

public import HMY.Iterate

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

lemma slack_of (b : Dense q h G) (hw : 10^150 ≤ w)
    (e : target q - 3*q ≤ marks G)
    (d : ∀ i, G i ≠ ∅ → 2*q ≤ 10^11*(#(G i):ℤ)) : Slack q h w G := by
  refine ⟨b.toPlain,?_⟩
  intro B gb eb hb
  refine ⟨gb,?_⟩
  intro A ga ea ha
  have et := ea.trans eb
  have hx := mul_le_mul_of_nonneg_right hw (loss_nn G B)
  have hq := b.qp
  have hl : 10^11*loss G A ≤ q := by
    have := loss_tri G B A
    omega
  refine ⟨b.sub ga et ?_,?_⟩
  · have := loss_marks et
    omega
  · intro i hi
    have := loss_row et i
    have ht : G i ≠ ∅ := by
      obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp hi
      exact ne_empty_of_mem (et _ hj)
    have := d i ht
    omega
end Removal

open Removal in
/-- A finite removal estimate on three consecutive orders and on N-2.
In particular q^2 / (8 w^8) unoriented copies suffice for this bound,
where w is any fixed integer at least 10^150. -/
theorem delete_few {w : ℤ} (hw : 10^150 ≤ w) (hd : 10^30*w^12 ≤ q)
    (g : Plain G) (lo : -2 ≤ h) (hi : h ≤ 1)
    (sz : (Fintype.card X:ℤ)=q^2+q+1+h) (em : target q - 2*q ≤ marks G)
    (hs : w^8 * (#(squares G):ℤ) ≤ q^2) :
    ∃ K, Simple K ∧ Enlarge K G ∧ 10^6 * loss G K ≤ q := by
  obtain ⟨m,d⟩ := phase_exists hw hd
  have hq := d.large
  have ht : (#(squares G):ℤ) ≤ q^2 := by
    have hh : 1 ≤ w^8 := one_le_pow₀ d.wp
    linarith only [hs,mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg #(squares G))]
  have b : Dense q h G := ⟨g,by omega,lo,hi,sz,by omega,ht⟩
  obtain ⟨A,a,en,dg,hl⟩ := isolate b (by omega)
  have h1 := loss_marks en
  have h2 : target q - 3*q ≤ marks A := by omega
  have h3 := b.sub a en (by omega)
  have h4 : w^8 * (#(squares A):ℤ) ≤ q^2 :=
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card (square_sub en)))
      (by positivity : 0 ≤ w^8)).trans hs
  obtain ⟨K,k,ek,hk⟩ := iterate hw hd (slack_of h3 hw h2 dg) h4
  refine ⟨K,k,ek.trans en,?_⟩
  have := loss_tri G A K
  have := mul_le_mul_of_nonneg_right hw (loss_nn A K)
  omega

namespace Removal


end Removal

end
end HMY
