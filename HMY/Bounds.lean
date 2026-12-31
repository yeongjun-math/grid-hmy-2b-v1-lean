module

public import HMY.Energy

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma thin_cost (q : ℤ) (B : Board X X) : (#(thin q B) : ℤ) ≤ plusMass q B := by
  have he := cost_of_set (s := thin q B) (a := 1) (pos_nn q B) (by
    intro i hi
    simp only [mem_thin] at hi
    unfold posW
    omega)
  simpa [plusMass] using he

lemma high_cost (q : ℤ) (B : Board X X) : (#(high q B) : ℤ) ≤ negMass q B := by
  have he := cost_of_set (s := high q B) (a := 1) (neg_nn q B) (by
    intro i hi
    simp only [mem_high] at hi
    unfold negW
    omega)
  simpa [negMass] using he

lemma cp_total (q : ℤ) (B : Board X X) (i : X) : cp q B i ≤ plusMass q B :=
  weight_total (pos_nn q B) (B i)

lemma cp_nn (q : ℤ) (B : Board X X) (i : X) : 0 ≤ cp q B i :=
  sum_nonneg fun _ _ => pos_nn _ _ _

lemma seen_le_cp (hs : dual B = B) (q : ℤ) {i x : X} (hx : x ∈ B i) :
    posW q B i ≤ cp q B x :=
  single_le_sum (fun _ _ => pos_nn _ _ _) ((sym_mem hs).mp hx)

lemma mass (hB : Free B) (hs : dual B = B) (q : ℤ) (i : X) :
    ∑ x ∈ B i, (cp q B x - posW q B i) ≤ plusMass q B := by
  simpa only [hs, cp, plusMass] using mass_ineq hB (pos_nn q B) i

lemma mass_sub (hB : Free B) (hs : dual B = B) (q : ℤ) (i : X)
    {s : Finset X} (ht : s ⊆ B i) :
    ∑ x ∈ s, (cp q B x - posW q B i) ≤ plusMass q B :=
  (sum_le_sum_of_subset_of_nonneg ht
    (fun _ hx _ => sub_nonneg.mpr (seen_le_cp hs q hx))).trans (mass hB hs q i)

lemma high_req (hB : Free B) (hs : dual B = B) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) {i : X} (hi : i ∈ high q B) :
    q * negW q B i - 1 ≤ cp q B i := by
  have h0 := mem_high.mp hi
  unfold negW
  rw [max_eq_left (by omega : 0 ≤ -f q B i)]
  have hv := degree hB q h sz i
  have hw := c_upper hs q i
  linarith

lemma few_high_at (hB : Free B) (hs : dual B = B) (hq : 10000 ≤ q) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h)
    (hd : ∀ i, 1000*posW q B i ≤ 901*q) {b : ℤ} (hp : 1000*plusMass q B ≤ b*q)
    (i : X) : 98*(#(B i ∩ high q B) : ℤ) ≤ b := by
  have he (x : X) (hx : x ∈ B i ∩ high q B) :
      98*q ≤ 1000*(cp q B x - posW q B i) := by
    have ha := (mem_inter.mp hx).2
    have ht := high_req hB hs hh sz ha
    have hz : 1 ≤ negW q B x := by
      have := mem_high.mp ha
      unfold negW
      omega
    have := mul_le_mul_of_nonneg_left hz (show 0 ≤ q by omega)
    have := hd i
    omega
  have ht := isum_lo he
  rw [← mul_sum] at ht
  have hv := mass_sub hB hs q i (s := B i ∩ high q B) inter_subset_left
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  linarith only [ht,hv,hp]

lemma high_boot (hB : Free B) (hs : dual B = B) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h)
    {b : ℤ} (hsb : ∀ i, (#(B i ∩ high q B) : ℤ) ≤ b) :
    (q-1) * negMass q B ≤ b * plusMass q B := by
  have hl (i : X) (hi : i ∈ high q B) : (q-1)*negW q B i ≤ cp q B i := by
    have ht := high_req hB hs hh sz hi
    have hz : 1 ≤ negW q B i := by
      have := mem_high.mp hi
      unfold negW
      omega
    linarith
  have he := sum_le_sum hl
  rw [← mul_sum] at he
  have hm : ∑ i ∈ high q B, negW q B i = negMass q B := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_high] at hi
    unfold negW
    omega
  rw [hm] at he
  apply he.trans
  unfold cp plusMass
  rw [load_sum, hs, mul_sum]
  exact sum_le_sum fun x _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hsb x) (pos_nn _ _ _)

structure Bounds (q h : ℤ) (B : Board X X) : Prop where
  large : 10^30 ≤ q
  bot : -2 ≤ h
  top : h ≤ 1
  size : (Fintype.card X : ℤ) = q^2+q+1+h
  free : Free B
  sym : dual B = B
  pos : ∀ i, 1000*posW q B i ≤ 901*q
  neg : ∀ i, -3 ≤ f q B i
  P : 100*plusMass q B ≤ 301*q
  H : negMass q B ≤ 98

theorem initial_bounds (hB : Free B) (hs : dual B = B) (hq : 10^30 ≤ q)
    (hb : -2 ≤ h) (hh : h ≤ 1) (sz : (Fintype.card X : ℤ) = q^2+q+1+h)
    (hd : deficit q B ≤ 3*q) (dm : ∀ i, q < 10*(#(B i) : ℤ)) :
    Bounds q h B := by
  have low (i : X) : 1000*posW q B i ≤ 901*q := by
    have := dm i
    unfold posW f
    omega
  have he := small_energy hB hs (by omega) hh sz hd
  have hp := splitMass q B
  have hc := neg_cost q B
  have hz : 1000*plusMass q B ≤ 64000*q := by omega
  have h1 := few_high_at hB hs (by omega) hh sz low hz
  have h2 := high_boot hB hs hh sz (b := 654) (by intro i; have := h1 i; omega)
  have h3 : negMass q B ≤ 50000 := by
    apply le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
    linarith only [h2,hz,hq]
  have p : 100*plusMass q B ≤ 301*q := by omega
  have h4 := few_high_at hB hs (by omega) hh sz low (b := 3010) (by omega)
  have h5 := high_boot hB hs hh sz (b := 30) (by intro i; have := h4 i; omega)
  refine ⟨hq,hb,hh,sz,hB,hs,low,?_,p,?_⟩
  · intro i
    by_contra! he
    have hr := high_req hB hs hh sz (mem_high.mpr (show f q B i < 0 by omega))
    have hn := mul_le_mul_of_nonneg_left (show 4 ≤ negW q B i by unfold negW; omega)
      (show 0 ≤ q by omega)
    have ht := cp_total q B i
    omega
  · apply le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
    linarith only [h5,p,hq]

namespace Bounds
variable (e : Bounds q h B)

include e
lemma thin_bd : 100*(#(thin q B) : ℤ) ≤ 301*q := by
  have := thin_cost q B
  have := e.P
  omega

lemma high_bd : #(high q B) ≤ 100 := by
  have := high_cost q B
  have := e.H
  omega

lemma card_hi (i : X) : (#(B i) : ℤ) ≤ q+4 := by
  have := e.neg i
  unfold f at this
  omega

lemma card_lo (i : X) : 9*q ≤ 100*(#(B i) : ℤ) := by
  have := e.pos i
  unfold posW f at this
  omega

lemma c_lo (i : X) : cp q B i - 98 ≤ c q B i := by
  have := e.H
  have := c_lower e.sym q i
  omega

lemma miss_lo (i : X) : q*f q B i + cp q B i - 100 ≤ (#(miss B i) : ℤ) := by
  rw [degree e.free q h e.size]
  have := e.c_lo i
  have := e.bot
  omega

lemma miss_hi (i : X) : (#(miss B i) : ℤ) ≤ 1 + q*f q B i + cp q B i := by
  rw [degree e.free q h e.size]
  have := c_upper e.sym q i
  have := e.top
  omega
end Bounds


end
end HMY
