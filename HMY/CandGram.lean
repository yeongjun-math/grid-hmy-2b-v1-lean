module

public import HMY.CandCoreDegrees

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Full
open Removal Lift
open Twin (Wt)
variable {C H Q : Board X X} {s i j k l m u v w x y z a b t : X}
variable {D E F M P V : Wt X} {T S L J B₀ : Finset X}
variable {d e r n b₀ a₀ c₀ : ℤ} {Z I K S₀ T₀ L₀ W₁ : Finset X}
set_option exponentiation.threshold 10000

lemma restricted_gram (g : Plain A) (T : Finset X) (v : X → ℤ) :
    ∑ x ∈ T, (load A v x)^2 =
      ∑ i, ∑ j, (#((A i ∩ A j) ∩ T):ℤ) * (v i*v j) := by
  have he (i j : X) :
      (#((A i ∩ A j) ∩ T):ℤ) * (v i*v j) =
        ∑ x ∈ T, (ind (A i) x * v i) * (ind (A j) x * v j) := by
    have hh (x : X) : (ind (A i) x * v i) * (ind (A j) x * v j) =
        ind (A i) x * (ind (A j) x * (v i*v j)) := by ring
    simp_rw [hh]
    rw [inc_sum,inc_sum,sum_const,nsmul_eq_mul]
    rw [inter_comm T,inter_right_comm]
  simp_rw [he]
  have hh (i : X) : ∑ j, ∑ x ∈ T, (ind (A i) x * v i) * (ind (A j) x * v j) =
      ∑ x ∈ T, (ind (A i) x * v i) * ∑ j, (ind (A j) x * v j) := by
    rw [sum_comm]; simp_rw [mul_sum]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hm : ∑ i, ind (A i) x * v i = load A v x := by
    simp only [ind,sym_mem g.sym (i:=x)]
    simp [ite_mul,sum_ite_mem,load]
  rw [← sum_mul,hm,sq]

def higher (A : Board X X) : Wt X := fun i j => max (R A i j - 1) 0
lemma high_energy (A : Board X X) :
    ∑ i, ∑ j, (higher A i j)^2 ≤ wt (tax A) := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  unfold higher
  by_cases h : R A i j ≤ 1
  · rw [max_eq_right (by omega : R A i j - 1 ≤ 0),zero_pow (by decide : 2 ≠ 0)]
    exact tax_nn _ _ _
  rw [max_eq_left (by omega : 0 ≤ R A i j - 1)]
  unfold tax; linarith only [h]

namespace Roof
variable (p : Roof q A Z)
include p

lemma pos : 0 < q := by have := p.big; omega
lemma sym : dual A = A := p.plain.sym

lemma quadratic (v : X → ℤ) :
    10^5 * ∑ i, ∑ j, higher A i j * (v i*v j) ≤ q*∑ i, (v i)^2 := by
  let D : Wt X := fun i j => 10^5 * higher A i j
  have hh : ∑ i, ∑ j, D i j ^2 ≤ q^2 := by
    simp only [D,mul_pow,← mul_sum]
    linarith only [p.few,high_energy A,wt_nn (tax_nn A)]
  have he := rank_one D v p.pos.le hh
  simp only [D,mul_assoc,← mul_sum] at he
  exact he

lemma roof_energy (v : X → ℤ) (hn : ∀ i, 0 ≤ v i) :
    1000 * (∑ x ∈ Z, (load A v x)^2) ≤ 2000 * (∑ i, v i)^2 + q * ∑ i, (v i)^2 := by
  have h (i j : X) : 10^5 * ((#((A i ∩ A j) ∩ Z):ℤ) * (v i*v j)) ≤
      2*10^5*(v i*v j) + (if i=j then q*(v i)^2 else 0) +
        10^5*(higher A i j*(v i*v j)) := by
    by_cases he : i=j
    · subst j
      rw [ite_eq_left (rfl : i=i),inter_self]
      have ht := p.max i
      unfold touch at ht
      have hh : 0 ≤ higher A i i := le_max_right _ _
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (v i)),sq_nonneg (v i),
        mul_nonneg hh (sq_nonneg (v i))]
    rw [ite_eq_right he]
    have hh : (#((A i ∩ A j) ∩ Z):ℤ) ≤ 2 + higher A i j := by
      apply (Int.ofNat_le.mpr (card_le_card inter_subset_left)).trans
      have ht := R_le (G:=A) he
      unfold higher; omega
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (hn i) (hn j))]
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← mul_sum,← sum_mul] at hh
  rw [restricted_gram p.plain]
  linarith only [hh,p.quadratic v,
    mul_nonneg p.pos.le (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (v i)))]


lemma on_sets (T : Finset X) :
    1000 * (∑ i ∈ Z, (touch A T i)^2) ≤ 2000 * (#T:ℤ)^2 + q*(#T:ℤ) := by
  have h := p.roof_energy _ (ind_nn T)
  simp_rw [ind_sq,sum_ind,load_ind] at h
  exact h

lemma cap_sum :
    (∑ i ∈ Z, (touch A Z i)^2) ≤ 3*q^2 := by
  have he := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 1000*(#Z:ℤ)).trans p.size)).mpr p.size
  linarith only [he,p.on_sets Z,mul_le_mul_of_nonneg_left p.size p.pos.le,sq_nonneg q]

lemma incidences (T : Finset X) :
    1000*(tile (line A) T Z)^2 ≤ (#Z:ℤ)*(2000*(#T:ℤ)^2 + q*(#T:ℤ)) := by
  rw [tile_flip (line_sym p.plain) T,tile]
  simp_rw [stripe_line]
  have hh := sum_mul_sq_le_sq_mul_sq Z (fun _ => 1) (touch A T)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (p.on_sets T) (Int.natCast_nonneg (#Z))]

lemma at_most (h : Root q n) (T : Finset X) :
    100*tile (line A) T Z ≤ 150*n*(#T:ℤ) + q*n := by
  have hp := p.pos
  have hn := h.pos
  apply cs_root (by positivity)
  have he := mul_le_mul_of_nonneg_right p.size
    (show 0 ≤ 2000*(#T:ℤ)^2+q*(#T:ℤ) by positivity)
  have ht := mul_le_mul_of_nonneg_right h.low (show 0 ≤ (150*(#T:ℤ)+q)^2 by positivity)
  linarith only [he,p.incidences T,ht,
    show 0 ≤ q*(#T:ℤ)^2 by positivity,show 0 ≤ q^2*(#T:ℤ) by positivity,
    show 0 ≤ q^3 by positivity]

end Roof

end Full

end
end HMY
