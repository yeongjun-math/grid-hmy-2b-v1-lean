module

public import HMY.MinusRange

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

lemma nats_minus {v t : ℕ} (r : Arith v) :
    2*(((v*(v+1)^2/2-v+t:ℕ):ℤ)) = target v-2*(v:ℤ)+2*(t:ℤ) := by
  have hq := r.large.base
  have hh := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ ((v:ℤ)+1)^2 by nlinarith)
    (Int.natCast_nonneg v)
  have he : 2*(v:ℤ) ≤ target v := by unfold target; linarith
  have := target_nat v r.even
  omega

theorem minus_spectrum (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {v t : ℕ} {w : ℤ} (r : Arith v) (hF : Fintype.card F=v) (d : Window v w t) :
    IsLeast (cycleSpectrum (v^2+v) (v*(v+1)^2/2-v+t)) (t*(v-1)) := by
  have hq := r.large.base
  have h1 : 1 ≤ v := by omega
  have hn : ((t*(v-1):ℕ):ℤ) = (t:ℤ)*((v:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub h1,Nat.cast_one]
  constructor
  · have hv : Affine.ord F = (v:ℤ) := by simp [Affine.ord,hF]
    have hs := Affine.card_point F
    rw [hv] at hs
    have hreg := Affine.reg F
    rw [hv] at hreg
    have p : PlaneData v (Affine.base F) (Affine.mat F) :=
      ⟨by omega,r.even,hs,off_looped (Affine.free F) (Affine.sym F),hreg⟩
    let u := Affine.tip F
    have hu : u ∈ loops (Affine.mat F) := by rw [Affine.absolute]; exact mem_insert_self _ _
    obtain ⟨H,h,hx,hm,hc⟩ := punctured_matching p hu (t:=t) (by have := d.fit; omega)
    have he : Fintype.card (Other u) = v^2+v := by
      have hd : (Fintype.card (Other u):ℤ) = (v:ℤ)^2+v := by rw [card_other,hs]; omega
      exact_mod_cast hd
    let e := Fintype.equivFinOfCardEq he
    refine cycleSpectrum_iff.mpr ⟨_,transport_plain e (plain_away h u),?_,?_⟩
    · have h0 : mute H u = H := by
        funext i
        ext j
        rw [mem_mute]
        refine ⟨And.left,fun hj => ⟨hj,?_,?_⟩⟩
        · intro hh; subst i; simp [hx] at hj
        · intro hh; subst j; have := h.flip hj; simp [hx] at this
      rw [transport_count,away_count,h0,hm,Affine.base_count,hv,nats_minus r]
    · rw [transport_copies,copies_isolated_away hx]
      exact Int.ofNat_inj.mp (hc.trans hn.symm)
  · intro c hc
    obtain ⟨H,h,hm,rfl⟩ := cycleSpectrum_iff.mp hc
    rw [nats_minus r] at hm
    have ht := minus_linear r d h (by simp) hm
    rw [← hn] at ht
    exact Int.ofNat_le.mp ht

lemma free_at_zero {v m : ℕ} (h : 0 ∈ cycleSpectrum v m) : m ∈ edgeSpectrum v := by
  obtain ⟨G,g,he,hh⟩ := cycleSpectrum_iff.mp h
  exact spectrum_iff.mpr ⟨G,⟨g.sym,g.diag,(copies_free g).mp hh⟩,he⟩

theorem max_plane (g : Simple G) (r : Arith q) (sz : (Fintype.card X:ℤ) = q^2+q+1) :
    marks G ≤ target q := by
  have hq := r.large.base
  by_contra! hn
  obtain ⟨Q,p,en⟩ := base_stability g r sz (by omega)
  exact hn.not_ge ((marks_mono en).trans (p.cap r))

/-- All three orders use the same absolute constant and the same threshold. -/
theorem three_linear :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2:ℕ)^a
      let E := q*(q+1)^2/2
      IsGreatest (edgeSpectrum (q^2+q)) (E-q) ∧
      IsGreatest (edgeSpectrum (q^2+q+1)) E ∧
      IsGreatest (edgeSpectrum (q^2+q+2)) (E+2) ∧
      ∀ t : ℕ, width*t ≤ q →
        IsLeast (cycleSpectrum (q^2+q) (E-q+t)) (t*(q-1)) ∧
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
  have d := h₂ 0 (by simp)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,via_field _ r hf,fun t ht =>
    ⟨minus_spectrum _ r hf (h₂ t ht),plane_spectrum _ r hf (h₂ t ht),
    extra_spectrum _ r hf (h₂ t ht)⟩⟩
  · exact free_at_zero (by simpa using (minus_spectrum _ r hf d).1)
  · intro m h
    obtain ⟨G,g,hg⟩ := spectrum_iff.mp h
    have hu := order_minus_one g r (by simp)
    have := nats_minus (t := 0) r
    omega
  · exact free_at_zero (by simpa using (plane_spectrum _ r hf d).1)
  · intro m h
    obtain ⟨G,g,hg⟩ := spectrum_iff.mp h
    have hu := max_plane g r (by simp)
    have := nats_plane (t := 0) r.even
    omega

end
end HMY
