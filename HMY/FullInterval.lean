module

public import HMY.FullEquality

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

theorem field_full_spectrum (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {v t : ℕ} (r : Arith v) (hF : Fintype.card F=v) 
    (m : FullMinimum v) (ht : 2*t ≤ v) :
    IsLeast (cycleSpectrum (v^2+v+1) (v*(v+1)^2/2+t)) (t*(v-1)) := by
  have hq := r.large.base
  have h1 : 1 ≤ v := by omega
  have hn : ((t*(v-1):ℕ):ℤ) = (t:ℤ)*((v:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub h1,Nat.cast_one]
  constructor
  · have hv : Affine.ord F = (v:ℤ) := by simp [Affine.ord,hF]
    have p : Polar v (Affine.base F) := by rw [← hv]; exact Affine.polar F
    obtain ⟨B,a⟩ := PlaneData.ofPolar p r
    obtain ⟨H,h,hm,hc⟩ := plane_matching a (t:=t) (by omega)
    have he : Fintype.card (Affine.Point F) = v^2+v+1 := by exact_mod_cast p.sz
    let e := Fintype.equivFinOfCardEq he
    refine cycleSpectrum_iff.mpr ⟨_,transport_plain e h,?_,?_⟩
    · rw [transport_count,hm,Affine.base_count,hv,nats_plane r.even]
    · rw [transport_copies]
      exact Int.ofNat_inj.mp (hc.trans hn.symm)
  · intro c hc
    obtain ⟨H,h,hm,rfl⟩ := cycleSpectrum_iff.mp hc
    rw [nats_plane r.even] at hm
    have ht := (m h (by simp) hm (Int.natCast_nonneg _) (by omega)).1
    rw [← hn] at ht
    exact Int.ofNat_le.mp ht


/-- The entire interval in He--Ma--Yang Question 10.5, including
attainment and the endpoint. -/
theorem full_interval :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2:ℕ)^a
      let E := q*(q+1)^2/2
      ∀ t : ℕ, 2*t ≤ q →
        IsLeast (cycleSpectrum (q^2+q+1) (E+t)) (t*(q-1)) := by
  classical
  obtain ⟨a₁,ha⟩ := for_powers
  obtain ⟨m,_,hm⟩ := full_classification
  refine ⟨max (max a₁ 1) m.toNat,?_⟩
  intro a h
  have hw : a ≤ 2^a := by
    clear h
    induction a with
    | zero => simp
    | succ k ih =>
      have := Nat.two_pow_pos k
      rw [pow_succ]
      omega
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  have hf : Fintype.card (GaloisField 2 a) = 2^a := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 a (by omega)]
  have r := ha a (by omega)
  have H : FullMinimum ((2^a:ℕ):ℤ) := hm (q:=((2^a:ℕ):ℤ)) (by omega) r
  exact fun _ ht => field_full_spectrum _ r hf H ht


end
end HMY
