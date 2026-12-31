module

public import HMY.ExtraRange
public import HMY.BuildMatching
public import HMY.Excess
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- The coefficient is displayed for definiteness only. -/
def width : ℕ := 100*(10^150)^8

lemma arith_powers :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2:ℕ)^a
      Arith q ∧ 1 ≤ a ∧ ∀ t : ℕ, width*t ≤ q → Window q (10^150) t := by
  obtain ⟨a₁,h⟩ := for_powers
  let n : ℕ := 10^30*(10^150)^12
  refine ⟨max 1 (max a₁ n),?_⟩
  intro a ha
  have hw : a ≤ 2^a := by
    clear ha
    induction a with
    | zero => simp
    | succ k ih =>
      have := Nat.two_pow_pos k
      rw [pow_succ]
      omega
  have hn : n ≤ 2^a := (le_max_right _ _).trans ((le_max_right _ _).trans (ha.trans hw))
  refine ⟨h a (by omega),by omega,?_⟩
  intro t ht
  refine ⟨le_rfl,?_,Int.natCast_nonneg _,?_⟩
  · unfold n at hn
    exact_mod_cast hn
  · unfold width at ht
    exact_mod_cast ht

lemma nats_plane {v t : ℕ} (h : 2 ∣ (v:ℤ)) :
    2*(((v*(v+1)^2/2+t:ℕ):ℤ)) = target v+2*(t:ℤ) := by
  have := target_nat v h
  omega

theorem plane_spectrum (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {v t : ℕ} {w : ℤ} (r : Arith v) (hF : Fintype.card F=v) (d : Window v w t) :
    IsLeast (cycleSpectrum (v^2+v+1) (v*(v+1)^2/2+t)) (t*(v-1)) := by
  have hq := r.large.base
  have h1 : 1 ≤ v := by omega
  have hn : ((t*(v-1):ℕ):ℤ) = (t:ℤ)*((v:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub h1,Nat.cast_one]
  constructor
  · have hv : Affine.ord F = (v:ℤ) := by simp [Affine.ord,hF]
    have p : Polar v (Affine.base F) := by rw [← hv]; exact Affine.polar F
    obtain ⟨B,a⟩ := PlaneData.ofPolar p r
    obtain ⟨H,h,hm,hc⟩ := plane_matching a (t:=t) (by have := d.fit; omega)
    have he : Fintype.card (Affine.Point F) = v^2+v+1 := by exact_mod_cast p.sz
    let e := Fintype.equivFinOfCardEq he
    refine cycleSpectrum_iff.mpr ⟨_,transport_plain e h,?_,?_⟩
    · rw [transport_count,hm,Affine.base_count,hv,nats_plane r.even]
    · rw [transport_copies]
      exact Int.ofNat_inj.mp (hc.trans hn.symm)
  · intro c hc
    obtain ⟨H,h,hm,rfl⟩ := cycleSpectrum_iff.mp hc
    rw [nats_plane r.even] at hm
    have ht := plane_linear r d h (by simp) hm
    rw [← hn] at ht
    exact Int.ofNat_le.mp ht

theorem extra_spectrum (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {v t : ℕ} {w : ℤ} (r : Arith v) (hF : Fintype.card F=v) (d : Window v w t) :
    IsLeast (cycleSpectrum (v^2+v+2) (v*(v+1)^2/2+2+t)) ((t+1).choose 2) := by
  have hq := r.large.base
  refine ⟨excess_field F r hF (by have := d.fit; omega),?_⟩
  intro c hc
  obtain ⟨H,h,hm,rfl⟩ := cycleSpectrum_iff.mp hc
  rw [nat_excess r.even] at hm
  have ht := extra_linear r d h (by simp) hm
  have hh := pairs_nat (t+1)
  rw [Nat.cast_add,Nat.cast_one,pairs] at hh
  have he : (((t+1).choose 2):ℤ) ≤ (copies H:ℤ) := by linarith only [hh,ht]
  exact Int.ofNat_le.mp he

/-- Simultaneously at the plane order and one vertex beyond it.
The interval has length proportional to q, with a small coefficient. -/
theorem two_linear :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2:ℕ)^a
      let E := q*(q+1)^2/2
      IsGreatest (edgeSpectrum (q^2+q+2)) (E+2) ∧
      ∀ t : ℕ, width*t ≤ q →
        IsLeast (cycleSpectrum (q^2+q+1) (E+t)) (t*(q-1)) ∧
        IsLeast (cycleSpectrum (q^2+q+2) (E+2+t)) ((t+1).choose 2) := by
  classical
  obtain ⟨a₀,ha⟩ := arith_powers
  refine ⟨a₀,?_⟩
  intro a h
  obtain ⟨r,h₁,h₂⟩ := ha a h
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  have hf : Fintype.card (GaloisField 2 a) = 2^a := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 a (by omega)]
  exact ⟨via_field _ r hf,fun t ht => ⟨plane_spectrum _ r hf (h₂ t ht),
    extra_spectrum _ r hf (h₂ t ht)⟩⟩


end
end HMY
