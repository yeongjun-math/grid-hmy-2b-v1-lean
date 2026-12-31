module

public import HMY.CandUniformRemoval

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {H Q : Board X X} {t : ℤ}

lemma price_scalar {a b d w M : ℤ} (hq : 100 ≤ q)
    (cap : w ≤ b) (hd : 0 ≤ d) (ha : a ≤ 2*q-3) (hM : M ≤ t*(q-1))
    (he : a = 2*t + (b-w) + d) (hs : a*(2*(q-1)-d) ≤ 4*M) :
    w=b ∧ d=0 ∧ M=t*(q-1) := by
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ 2*q-2-a by omega) hd
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ 2*q-2 by omega)
    (show 0 ≤ b-w by omega)
  have h₃ : (b-w)+d ≤ 0 := by
    linarith only [h₁,h₂,hM,hs,congrArg (fun x : ℤ => x*(2*q-2)) he]
  have hw : w=b := by omega
  have hz : d=0 := by omega
  rw [show a=2*t by omega,hz] at hs
  exact ⟨hw,hz,le_antisymm hM (by linarith only [hs])⟩

/-- Losses are directed. A sharp host path count allows almost q
new undirected edges, even after accounting for deleted host edges. -/
lemma wide_price (g : Simple G) (h : Plain H) {b : ℤ}
    (hq : 100 ≤ q) (cap : marks G ≤ b) (hm : marks H = b+2*t)
    (ha : loss H G ≤ 2*q-3) (hM : (copies H:ℤ) ≤ t*(q-1))
    (sharp : ∀ i j, j ∈ H i → j ∉ G i → q-1 ≤ paths G i j) :
    Paid q b t H G := by
  have he : loss H G = 2*t + (b-marks G) + loss G H := by have := marks_diff H G; omega
  obtain ⟨hc,hd,hc'⟩ := price_scalar hq cap (loss_nn G H) ha hM he (charge_host g h sharp)
  have en := enlarge_zero hd
  have hl (p : X × X) (hp : p ∈ sheet H \ sheet G) : q-1 ≤ paths G p.1 p.2 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact sharp _ _ (mem_sheet.mp h1) (fun hh => h2 (mem_sheet.mpr hh))
  have hs := isum_lo hl
  rw [← loss,← pathBill,he,hc,hd] at hs
  have ht := count_by_added h g.plain en
  rw [hc', (copies_free g.plain).mpr g.free,Nat.cast_zero] at ht
  have hi : pathBill H G = (2*t)*(q-1) := by
    linarith only [hs,ht,Int.natCast_nonneg #(extraSquares H G)]
  refine ⟨hc,en,hc',?_,?_⟩
  · apply card_eq_zero.mp
    have : (#(extraSquares H G):ℤ) = 0 := by linarith only [ht,hi]
    omega
  · intro i j hj hn
    have hp : (i,j) ∈ sheet H \ sheet G :=
      mem_sdiff.mpr ⟨mem_sheet.mpr hj,fun h => hn (mem_sheet.mp h)⟩
    exact ((sum_eq_sum_iff_of_le hl).mp (by
      rw [sum_const,nsmul_eq_mul,← loss,← pathBill,hi,he,hc,hd]
      ring) _ hp).symm


end
end HMY
