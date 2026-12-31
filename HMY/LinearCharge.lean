module

public import HMY.Coarse
public import HMY.SurplusNorm
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

variable {T : Finset X} {r D : ℤ}

lemma induced_paths (g : Simple Q) (V : Finset X) :
    (incSum Q V V)^2 ≤ 2*(#V:ℤ)^3 := by
  have hs := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℤ)) (touch Q V)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  have hh : ∑ i ∈ V, (touch Q V i)^2 = (∑ i ∈ V, pairs (touch Q V i)) + incSum Q V V := by
    rw [incSum,← sum_add_distrib]
    apply sum_congr rfl; intro x _; unfold pairs; ring
  rw [hh] at hs
  have ht : ∑ i ∈ V, pairs (touch Q V i) ≤ toll Q V := weight_total (fun _ => pairs_nn _) _
  rw [witness_count g.free g.sym] at ht
  have hc : 0 ≤ incSum (miss Q) V V := sum_nonneg fun _ _ => touch_nn _ _ _
  have hl : incSum Q V V ≤ (#V:ℤ)*(#V:ℤ) :=
    isum_hi (w:=touch Q V) fun _ _ => Int.ofNat_le.mpr (card_le_card inter_subset_right)
  have he : (∑ i ∈ V, pairs (touch Q V i)) + incSum Q V V ≤ 2*(#V:ℤ)^2 := by
    unfold pairs at ht ⊢
    linarith only [ht,hc,hl,Int.natCast_nonneg #V]
  exact hs.trans ((mul_le_mul_of_nonneg_left he (Int.natCast_nonneg #V)).trans (by
    exact le_of_eq (by ring)))

lemma large_subset_toll (g : Simple Q) (p : DiamTwo Q) {V : Finset X}
    {s : ℤ} (ht : (#V:ℤ) = s-1000) (hs : 10000 ≤ s) (hd : 10000 ≤ D)
    (he : 100*s ≤ D^2) :
    s*(s-D) ≤ toll Q V := by
  have hx := induced_paths g V
  have hm : incSum (miss Q) V V ≤ incSum Q V V := by
    apply sum_le_sum
    intro i _
    apply Int.ofNat_le.mpr
    apply card_le_card
    apply inter_subset_inter _ (Subset.refl _)
    intro j h
    obtain ⟨hn,h⟩ := mem_miss.mp h
    by_contra hh
    exact (ne_empty_iff_nonempty.mpr (p i j hn.symm hh)) h
  have hl : 2*incSum Q V V ≤ D*s := by
    apply Removal.cs_root (by positivity : 0 ≤ D*s)
    have hi : (#V:ℤ)^3 ≤ s^3 := pow_le_pow_left₀ (by positivity) (by omega) 3
    linarith only [hx,hi,mul_le_mul_of_nonneg_right he (sq_nonneg s),show 0 ≤ s^3 by positivity]
  rw [witness_count g.free g.sym,ht,pairs]
  linarith only [hm,hl,mul_le_mul_of_nonneg_right hd (show 0 ≤ s by omega),hs]

lemma high_touch {s a : ℤ} (hs : 10000 ≤ s) (ha : s ≤ 20*a) :
    s^2 ≤ 1000*pairs a := by
  have ht := sq_le_sq' (by omega : -(20*a) ≤ s) ha
  have hl : 2 ≤ a := by omega
  unfold pairs
  nlinarith only [ht,hl]

/-- A linear minorant through r(r-D). Its slope does not change when an
edge is restored. The coarse bound stops the argument beyond 4r. -/
theorem linear_attachment (p : DiamTwo Q) (u : Attachment Q A T r)
    (hd : 10000 ≤ D) (hr : D ≤ r) (he : 400*r ≤ D^2) :
    r*(r-D) ≤ toll A T := by
  rw [← one_mul (toll A T)]
  apply attachment_induction (c:=1) (k:=r) (F:=fun s => r*(s-D)) (by decide)
    (fun s _ => by linarith) _ u le_rfl
  intro B U s a hs _ step
  rw [one_mul]
  by_contra! hn
  have h0 : 10000 ≤ s := by omega
  have h1 : 0 ≤ r := by omega
  have h2 : s ≤ 4*r := by
    by_contra! h
    have ht := coarse_attachment p a (by omega)
    linarith only [ht,hn,mul_le_mul_of_nonneg_right h.le (show 0 ≤ s by omega),
      mul_nonneg h1 (show 0 ≤ D by omega)]
  let C := univ.filter fun i => s ≤ 20*touch B U i
  have hc (x y : X) (hxy : y ∈ Q x) (h : y ∉ B x) : x ∈ C ∨ y ∈ C := by
    have hh := step x y hxy h
    simp only [C,mem_filter,mem_univ,true_and]
    ring_nf at hh
    omega
  have hl : (#C:ℤ) * s^2 ≤ 1000*toll B U := by
    unfold toll
    rw [mul_sum]
    exact cost_of_set (fun i => mul_nonneg (by decide) (pairs_nn _)) fun i hi =>
      high_touch h0 (mem_filter.mp hi).2
  have hc' : (#C:ℤ) ≤ 1000 := by
    apply le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)
    linarith only [hl,hn,mul_le_mul_of_nonneg_right hs (by omega : 0 ≤ s),
      mul_nonneg h1 (show 0 ≤ D by omega)]
  obtain ⟨V,hv,hV,hv'⟩ := intact a C hc
  obtain ⟨W,hw,ht⟩ := pick_subset (s:=V) (a:=s-1000) (by omega) (by omega)
  have hx := large_subset_toll a.g p ht h0 hd (by omega)
  have hm := hx.trans (toll_mono (show Enlarge Q Q from fun _ => Subset.refl _) hw)
  rw [hv'] at hm
  have hh := hm.trans (toll_mono (show Enlarge B B from fun _ => Subset.refl _) hv)
  exact hn.not_ge ((mul_le_mul_of_nonneg_right hs (show 0 ≤ s-D by omega)).trans hh)


end
end HMY
