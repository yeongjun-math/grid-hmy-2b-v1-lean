module

public import HMY.PolarPaths

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

lemma common_plain (g : Plain G) (h : Plain H) : Plain (commonBoard G H) := by
  refine ⟨sym_of_mem ?_,fun i e => g.diag _ (mem_inter.mp e).1⟩
  intro i j e
  exact mem_inter.mpr ⟨g.flip (mem_inter.mp e).1,h.flip (mem_inter.mp e).2⟩

lemma common_comm (G H : Board X X) : commonBoard G H = commonBoard H G := by
  funext i; exact inter_comm _ _

lemma common_cost (G H : Board X X) : loss G (commonBoard G H) = loss G H := by
  have en : Enlarge (commonBoard G H) G := fun _ => inter_subset_left
  rw [← common_loss G H,marks_diff,loss_enlarge en,sub_zero]

lemma enlarge_zero (he : loss G H = 0) : Enlarge G H := by
  intro i j hj
  by_contra hn
  have h := card_pos.mpr (show (sheet G \ sheet H).Nonempty from
    ⟨(i,j),mem_sdiff.mpr ⟨mem_sheet.mpr hj,fun h => hn (mem_sheet.mp h)⟩⟩)
  unfold loss at he
  omega

lemma charge_host (g : Simple G) (h : Plain H) {r : ℤ}
    (hr : ∀ i j, j ∈ H i → j ∉ G i → r ≤ paths G i j) :
    loss H G * (2*r - loss G H) ≤ 4*(copies H:ℤ) := by
  let A := commonBoard H G
  have a : Plain A := common_plain h g.plain
  have e1 : Enlarge A H := fun _ => inter_subset_left
  have e2 : Enlarge A G := fun _ => inter_subset_right
  have hp (i j) (hj : j ∈ H i) (hn : j ∉ A i) : 2*r-loss G H ≤ 2*paths A i j := by
    have hx : j ∉ G i := fun hh => hn (mem_inter.mpr ⟨hj,hh⟩)
    have hl := path_half g a e2 (h.ne hj).symm hx
    have hc : marks G - marks A = loss G H := by
      unfold A; rw [common_comm,common_loss]
    have := hr i j hj hx
    omega
  have he := charge_added h a e1 (by decide) hp
  rw [show loss H A = loss H G from common_cost _ _] at he
  linarith only [he,Int.natCast_nonneg (copies A)]

lemma spend_scalar {b w t a d M : ℤ} (hq : 100 ≤ q)
    (cap : w ≤ b) (hn : 0 ≤ a) (hn' : 0 ≤ d) (ha : 10*a ≤ q) (hM : M ≤ t*(q-1))
    (he : a = 2*t+(b-w)+d)
    (weak : a*(2*(q-3)-d) ≤ 4*M)
    (sharp : w=b → a*(2*(q-1)-d) ≤ 4*M) :
    w=b ∧ d=0 ∧ M=t*(q-1) := by
  have h0 : 0 ≤ d*(2*q-2-a) := mul_nonneg hn' (by omega)
  have hw : w=b := by
    by_contra h
    have hl : 1 ≤ b-w := by omega
    linarith only [mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ q-1),
      congrArg (fun z : ℤ => z*(q-1)) he,h0,weak,ha,hq,hM]
  have h1 := sharp hw
  have hd : d=0 := by
    by_contra h
    have ht := mul_le_mul_of_nonneg_right (by omega : 1 ≤ d) (by omega : 0 ≤ 2*q-2-a)
    have hh : a=2*t+d := by omega
    linarith only [ht,congrArg (fun z : ℤ => z*(q-1)) hh,h1,ha,hq,hM]
  refine ⟨hw,hd,le_antisymm hM ?_⟩
  rw [show a=2*t by omega,hd] at h1
  linarith only [h1]

structure Paid (q b t : ℤ) (H G : Board X X) : Prop where
  full : marks G = b
  en : Enlarge G H
  exactCount : (copies H:ℤ) = t*(q-1)
  none : extraSquares H G = ∅
  price : ∀ i j, j ∈ H i → j ∉ G i → paths G i j = q-1

theorem price (g : Simple G) (h : Plain H) {b t : ℤ}
    (hq : 100 ≤ q) (cap : marks G ≤ b) (hm : marks H = b+2*t)
    (ha : 10*loss H G ≤ q) (hM : (copies H:ℤ) ≤ t*(q-1))
    (weak : ∀ i j, j ∈ H i → j ∉ G i → q-3 ≤ paths G i j)
    (sharp : marks G=b → ∀ i j, j ∈ H i → j ∉ G i → q-1 ≤ paths G i j) :
    Paid q b t H G := by
  have he : loss H G = 2*t + (b-marks G) + loss G H := by have := marks_diff H G; omega
  obtain ⟨hc,hd,hc'⟩ := spend_scalar hq cap (loss_nn H G) (loss_nn G H) ha hM he
    (charge_host g h weak) (fun hh => charge_host g h (sharp hh))
  have en := enlarge_zero hd
  have hl (p : X × X) (hp : p ∈ sheet H \ sheet G) : q-1 ≤ paths G p.1 p.2 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact sharp hc _ _ (mem_sheet.mp h1) (fun hh => h2 (mem_sheet.mpr hh))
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
