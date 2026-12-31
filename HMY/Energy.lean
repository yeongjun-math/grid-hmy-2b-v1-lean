module

public import HMY.Weights

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def posW (q : ℤ) (B : Board X X) (i : X) : ℤ := max (f q B i) 0
def negW (q : ℤ) (B : Board X X) (i : X) : ℤ := max (-f q B i) 0
def cp (q : ℤ) (B : Board X X) (i : X) : ℤ := load B (posW q B) i
def high (q : ℤ) (B : Board X X) := univ.filter (fun i => f q B i < 0)
def plusMass (q : ℤ) (B : Board X X) : ℤ := ∑ i, posW q B i
def negMass (q : ℤ) (B : Board X X) : ℤ := ∑ i, negW q B i
def energy (q : ℤ) (B : Board X X) : ℤ := ∑ i, (negW q B i)^2
def centered (q : ℤ) (B : Board X X) (i : X) : ℤ :=
  (q+1) * load B (negW q B) i - negMass q B

@[simp] lemma mem_high {i : X} : i ∈ high q B ↔ f q B i < 0 := by simp [high]

lemma pos_nn (q : ℤ) (B : Board X X) (i : X) : 0 ≤ posW q B i := le_max_right _ _
lemma neg_nn (q : ℤ) (B : Board X X) (i : X) : 0 ≤ negW q B i := le_max_right _ _
lemma negMass_nn (q : ℤ) (B : Board X X) : 0 ≤ negMass q B :=
  sum_nonneg (fun i _ => neg_nn q B i)

lemma splitW (q : ℤ) (B : Board X X) (i : X) :
    posW q B i = f q B i + negW q B i := by unfold posW negW; omega

lemma splitMass (q : ℤ) (B : Board X X) : plusMass q B = deficit q B + negMass q B := by
  simp [plusMass, splitW, sum_add_distrib, deficit, negMass]

lemma neg_cost (q : ℤ) (B : Board X X) : negMass q B ≤ energy q B := by
  apply sum_le_sum
  intro i _
  let z := negW q B i
  change z ≤ z^2
  by_cases hz : z = 0
  · simp [hz]
  have h0 : 0 ≤ z := neg_nn _ _ _
  nlinarith [show 1 ≤ z by omega]

lemma sym_mem (hs : dual B = B) {i j : X} : i ∈ B j ↔ j ∈ B i := by
  nth_rw 1 [← hs]
  exact mem_dual

lemma sym_degree (hs : dual B = B) (q : ℤ) (i : X) :
    c q B i = load B (f q B) i := by simp [c, hs, load]

lemma c_clip (hs : dual B = B) (q : ℤ) (i : X) :
    c q B i + load B (negW q B) i = cp q B i := by
  simp [sym_degree hs, cp, load, splitW, sum_add_distrib]

lemma c_upper (hs : dual B = B) (q : ℤ) (i : X) : c q B i ≤ cp q B i := by
  rw [← c_clip hs]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => neg_nn _ _ j)

lemma c_lower (hs : dual B = B) (q : ℤ) (i : X) :
    cp q B i - negMass q B ≤ c q B i := by
  have he : load B (negW q B) i ≤ negMass q B := weight_total (neg_nn q B) _
  have := c_clip hs q i
  omega

lemma deg_f (q : ℤ) (B : Board X X) (i : X) :
    (#(B i) : ℤ) = q+1-f q B i := by unfold f; omega

lemma sum_c (hs : dual B = B) (q : ℤ) :
    ∑ i, c q B i = (q+1)*deficit q B - ∑ i, (f q B i)^2 := by
  simp_rw [sym_degree hs]
  rw [load_all, hs, deficit, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [deg_f q B i]
  ring

lemma f_square (hB : Free B) (hs : dual B = B)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) :
    ∑ i, (f q B i)^2 ≤ h * (Fintype.card X : ℤ) + (2*q+1)*deficit q B := by
  have he : 0 ≤ ∑ i, (#(miss B i) : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  simp_rw [degree hB q h sz] at he
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← mul_sum, sum_c hs, ← deficit] at he
  linarith

lemma high_sum (hs : dual B = B) (q : ℤ) :
    ∑ i, load B (negW q B) i = (q+1) * negMass q B + energy q B := by
  rw [load_all, hs, negMass, energy, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [deg_f q B i]
  unfold negW
  by_cases he : f q B i ≤ 0
  · rw [max_eq_left (by omega : 0 ≤ -f q B i)]
    ring
  · rw [max_eq_right (by omega : -f q B i ≤ 0)]
    ring

lemma center_square (hB : Free B) (hs : dual B = B) (hq : 1 ≤ q) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) (hd : ∀ i, (#(B i) : ℤ) ≤ 4*q) :
    ∑ i, (centered q B i)^2 ≤ 4*q*(q+1)^2 * energy q B := by
  have he : ∑ i, (load B (negW q B) i)^2 ≤ 4*q*energy q B + (negMass q B)^2 :=
    load_square hB (neg_nn q B) (by rw [hs]; exact hd)
  have hv : (Fintype.card X : ℤ) ≤ (q+1)^2 := by linarith
  have ht := negMass_nn q B
  have hk : 0 ≤ energy q B := ht.trans (neg_cost q B)
  simp_rw [centered, sub_sq, mul_pow]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
  simp_rw [← mul_assoc (2 : ℤ) (q+1), ← sum_mul, ← mul_sum, high_sum hs]
  have hz : 0 ≤ 2*(q+1)*energy q B * negMass q B := by positivity
  have hm := mul_le_mul_of_nonneg_left he (sq_nonneg (q+1))
  have hn := mul_le_mul_of_nonneg_right hv (sq_nonneg (negMass q B))
  linarith only [hm,hn,hz]

lemma center_corr (hB : Free B) (hs : dual B = B) (hq : 2 ≤ q) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) (hd : deficit q B ≤ 3*q) :
    (q^2-4*q)*energy q B ≤ ∑ i, f q B i * centered q B i := by
  have ha (i : X) (_ : i ∈ univ) :
      q * (negW q B i)^2 - negW q B i ≤ negW q B i * load B (f q B) i := by
    rw [← sym_degree hs]
    have he := degree hB q h sz i
    unfold negW
    by_cases hn : f q B i ≤ 0
    · rw [max_eq_left (by omega : 0 ≤ -f q B i)]
      have hl : q*(-f q B i)-1 ≤ c q B i := by linarith
      linarith only [mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ -f q B i)]
    · rw [max_eq_right (by omega : -f q B i ≤ 0)]
      simp
  have he := sum_le_sum ha
  rw [sum_sub_distrib, ← mul_sum, ← energy, ← negMass] at he
  simp_rw [centered, mul_sub, ← mul_assoc, mul_comm (f q B _) (q+1),
    mul_assoc (q+1)]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← deficit, load_swap, hs]
  have ht := negMass_nn q B
  have hp := neg_cost q B
  have h1 := mul_le_mul_of_nonneg_left he (by omega : 0 ≤ q+1)
  have h2 := mul_le_mul_of_nonneg_right hd ht
  have h3 := mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ 4*q+1)
  have h4 : 0 ≤ (q-1)*energy q B := mul_nonneg (by omega) (ht.trans hp)
  linarith only [h1,h2,h3,h4]



lemma small_square (hB : Free B) (hs : dual B = B) (hq : 100 ≤ q) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) (hd : deficit q B ≤ 3*q) :
    ∑ i, (f q B i)^2 ≤ 8*q^2 := by
  have hv := mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg (Fintype.card X))
  have ht := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*q+1 by omega)
  apply (f_square hB hs sz).trans
  nlinarith

lemma small_energy (hB : Free B) (hs : dual B = B) (hq : 100 ≤ q) (hh : h ≤ 1)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) (hd : deficit q B ≤ 3*q) :
    energy q B ≤ 60*q := by
  have he := small_square hB hs hq hh sz hd
  have dm (i : X) : (#(B i) : ℤ) ≤ 4*q := by
    have hx := (single_le_sum (f := fun j => (f q B j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans he
    rw [deg_f q B i]
    by_contra!
    nlinarith
  have hc := center_corr hB hs (by omega) hh sz hd
  have ht := center_square hB hs (by omega) hh sz dm
  have hh₁ (i : X) (_ : i ∈ univ) :
      (16*q) * (f q B i * centered q B i) ≤
      64*q^2 * (f q B i)^2 + (centered q B i)^2 := by
    linarith only [sq_nonneg (8*q*f q B i - centered q B i)]
  have hh₂ := sum_le_sum hh₁
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hh₂
  have he₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 64*q^2 by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 16*q by omega)
  have h0 : 0 ≤ energy q B := (negMass_nn q B).trans (neg_cost q B)
  have hl : 11*q^2 ≤ 16*(q^2-4*q)-4*(q+1)^2 := by nlinarith
  have hl' := mul_le_mul_of_nonneg_right hl (show 0 ≤ q * energy q B by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 11*q^3 by positivity)
  linarith only [hl',he₁,hc₁,ht,hh₂, show 0 ≤ q^4 by positivity]


end
end HMY
