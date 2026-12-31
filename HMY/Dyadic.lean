module

public import HMY.Lower

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def transport (e : X ≃ Y) (G : Board X X) : Board Y Y := fun i => (G (e.symm i)).image e

@[simp] lemma mem_transport (e : X ≃ Y) (G : Board X X) (i j : Y) :
    j ∈ transport e G i ↔ e.symm j ∈ G (e.symm i) := by
  constructor
  · intro h
    obtain ⟨x,hx,e'⟩ := mem_image.mp h
    rwa [← e',e.symm_apply_apply]
  · exact fun h => mem_image.mpr ⟨_,h,e.apply_symm_apply _⟩

lemma transport_simple (e : X ≃ Y) (g : Simple G) : Simple (transport e G) := by
  refine ⟨sym_of_mem (fun _ _ h => (mem_transport _ _ _ _).mpr
    (g.flip ((mem_transport _ _ _ _).mp h))),
    fun _ h => g.diag _ ((mem_transport _ _ _ _).mp h),?_⟩
  apply free_of_rect
  intro i j p x hij hpx hp hx hp' hx'
  simp only [mem_transport] at hp hx hp' hx'
  exact hpx (e.symm.injective (g.free.rect
    (fun h => hij (e.symm.injective h)) hp hx hp' hx'))

lemma transport_count (e : X ≃ Y) (G : Board X X) : marks (transport e G) = marks G := by
  unfold marks
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [transport,e.symm_apply_apply,card_image_of_injective _ e.injective]

lemma pow_four {a : ℕ} (ha : 2 ≤ a) : 4 ∣ (2:ℕ)^a :=
  Nat.pow_dvd_pow 2 (m := 2) ha

lemma divisor_four {a d : ℕ} (hd : d ∣ 2^a) (hl : 3 ≤ d) : 4 ∣ d := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [hk] at hl ⊢
  apply pow_four
  by_contra! hh
  have := Nat.pow_le_pow_right (n := 2) (i := k) (j := 1) (by decide) (by omega)
  omega

theorem dyadic_nonsq {a : ℕ} (ha : 4 ≤ a) : ¬ IsSquare ((((2:ℕ)^a : ℕ) : ℤ) + 1) := by
  rintro ⟨z,hz⟩
  have sq : z.natAbs ^ 2 = (2:ℕ)^a+1 := by
    have h : (z.natAbs : ℤ)^2 = ((2:ℕ)^a : ℤ) + 1 := by
      rw [Int.natAbs_sq,sq]
      simpa using hz.symm
    exact_mod_cast h
  have hl := Nat.pow_le_pow_right (n := 2) (by decide) ha
  have hm : 4 ≤ z.natAbs := by
    by_contra! h
    have ht : z.natAbs^2 ≤ 3^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have he : (z.natAbs-1)*(z.natAbs+1) = 2^a := by
    have ht : z.natAbs - 1 + 1 = z.natAbs := by omega
    have hn : (z.natAbs-1)*(z.natAbs+1)+1 = z.natAbs^2 := by
      nlinarith [congrArg (fun n : ℕ => n*(z.natAbs+1)) ht]
    omega
  have h₁ := divisor_four (a := a) (d := z.natAbs-1) (by rw [← he]; exact dvd_mul_right _ _) (by omega)
  have h₂ := divisor_four (a := a) (d := z.natAbs+1) (by rw [← he]; exact dvd_mul_left _ _) (by omega)
  omega

lemma for_powers : ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → Arith (((2:ℕ)^a : ℕ) : ℤ) := by
  obtain ⟨n,hn⟩ := eventually_large
  refine ⟨max 4 n.toNat,?_⟩
  intro a ha
  have ht : a ≤ 2^a := by
    clear ha
    induction a with
    | zero => simp
    | succ k ih =>
      have := Nat.two_pow_pos k
      rw [pow_succ]
      omega
  refine Arith.ofFour (hn _ (by omega)) ?_
  exact_mod_cast pow_four (a := a) (by omega)


end
end HMY
