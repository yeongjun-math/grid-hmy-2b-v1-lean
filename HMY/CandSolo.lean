module

public import HMY.CandMoved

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

def alone (A : Board X X) (T : Finset X) :=
  (univ \ T).filter fun i => stripe (R A) (univ \ T) i = 0
def echo (A : Board X X) (S : Finset X) (i j : X) :=
  ∑ x ∈ A i ∩ clean A S, line A j (mate A x)
def direct (A : Board X X) (S : Finset X) (i : X) :=
  ∑ x ∈ A i ∩ clean A S, line A i (hub A (mate A x))

lemma solo_out (hi : i ∈ alone A T) : i ∈ univ \ T := (mem_filter.mp hi).1
lemma solo_zero (hi : i ∈ alone A T) (hj : j ∉ T) : R A i j = 0 := by
  have hh := stripe_single (R_nn A) (show j ∈ univ \ T from mem_sdiff.mpr ⟨mem_univ _,hj⟩) i
  rw [(mem_filter.mp hi).2] at hh
  exact le_antisymm hh (R_nn A i j)

lemma compress (A : Board X X) (D : Wt X) (i x : X) :
    stripe D (A x) i = ∑ y, line A x y * D i y := by
  unfold line
  rw [inc_sum,univ_inter]
  rfl

namespace Holes
variable (p : Holes q A S)
include p

lemma echo_norm (j : X) : ∑ i, (echo A S i j)^2 ≤ 12000*q^2 := by
  let T := (clean A S).filter fun x => mate A x ∈ A j
  have ht : (#T:ℤ) ≤ 102*q := by
    have hi : Set.InjOn (mate A) (↑T : Set X) := (clean_inj A S).mono
      (show (↑T:Set X) ⊆ ↑(clean A S) from fun _ h => (mem_filter.mp h).1)
    have hs : T.image (mate A) ⊆ A j := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hx).2
    rw [← card_image_of_injOn hi]
    exact (Int.ofNat_le.mpr (card_le_card hs)).trans (p.deg_bound j)
  have he (i : X) : echo A S i j = touch A T i := by
    have hh : (A i ∩ clean A S).filter (fun x => mate A x ∈ A j) = A i ∩ T := by
      ext; simp [T,and_assoc]
    simp [echo,line,ind,hh,touch]
  simp_rw [he]
  linarith only [p.touch_norm T,(sq_le_sq₀ (Int.natCast_nonneg _)
    ((Int.natCast_nonneg _).trans ht)).mpr ht,mul_le_mul_of_nonneg_left ht p.pos.le,sq_nonneg q]

lemma direct_count (pt : Holes q A T) : ∑ i ∈ alone A T, direct A S i ≤ 4*q^2 := by
  have he (i : X) : direct A S i = ∑ x ∈ clean A S,
      ind (A x) i * ind (A (hub A (mate A x))) i := by
    have hh (x : X) : ind (A x) i * ind (A (hub A (mate A x))) i =
        ind (A i) x * line A i (hub A (mate A x)) := by
      simp only [line,ind,p.adj (i:=i)]
    simp_rw [hh]
    rw [inc_sum,inter_comm]; rfl
  simp_rw [he]
  rw [sum_comm]
  have hh (x : X) (hx : x ∈ clean A S) :
      (∑ i ∈ alone A T, ind (A x) i * ind (A (hub A (mate A x))) i) ≤ 2 := by
    let h := hub A (mate A x)
    have hv : x ≠ h := fun e => (mem_sdiff.mp (clean_out hx)).2
      (e.symm ▸ p.in_hubs (clean_pair hx))
    have hi : alone A T ∩ A x ⊆ A x ∩ (univ \ T) := fun _ hy =>
      mem_inter.mpr ⟨(mem_inter.mp hy).2,solo_out (mem_inter.mp hy).1⟩
    rw [inc_sum]
    refine (weight_mono (ind_nn (A h)) hi).trans ?_
    unfold ind
    rw [← card_inter_sum,inter_comm (A h),inter_right_comm]
    exact pt.partial_code hv
  have ht := isum_hi hh
  have hl : (#(clean A S):ℤ) ≤ 2*q^2 := (Int.ofNat_le.mpr (card_le_univ _)).trans p.n_le
  linarith only [ht,hl]

lemma solo_step (pt : Holes q A T) (hi : i ∈ alone A T) (hx : x ∈ A i ∩ clean A S) :
    1 ≤ line A i (hub A (mate A x)) +
      ∑ j ∈ T, R A i j * line A j (mate A x) := by
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  have he := p.compare (clean_pair hb) i
  rw [clean_flip hb,pt.complete (solo_out hi),ite_self,zero_add,
    show line A i x = 1 by simp [line,ind,ha]] at he
  have ht : stripe (R A) (A (mate A x)) i = ∑ j ∈ T, R A i j * line A j (mate A x) := by
    rw [compress]
    have hh (j : X) : line A (mate A x) j * R A i j =
        R A i j * line A j (mate A x) := by rw [line_sym p.plain,mul_comm]
    simp_rw [hh]
    symm
    apply tile_ss
    intro j hj; rw [solo_zero hi hj,zero_mul]
  rw [ht] at he
  have := stripe_nn (U_nn A) (A (mate A x)) i
  omega

lemma solo_load (pt : Holes q A T) (hi : i ∈ alone A T) :
    touch A (clean A S) i ≤ direct A S i + ∑ j ∈ T, R A i j * echo A S i j := by
  have he := isum_lo (s:=A i ∩ clean A S) fun x hx => p.solo_step pt hi hx
  rw [mul_one,sum_add_distrib,← direct,sum_comm (s:=A i ∩ clean A S)] at he
  simp_rw [← mul_sum] at he
  exact he

end Holes

end Full

end
end HMY
