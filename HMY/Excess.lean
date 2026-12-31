module

public import HMY.AttachExample
public import HMY.HeMaYang
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- All cycle counts at a prescribed edge count. The cardinality on the
last line distinguishes the four possible starts and the two directions. -/
def cycleSpectrum (n m : ℕ) : Set ℕ :=
  {c | ∃ G : Fin n → Finset (Fin n),
    (∀ i j, j ∈ G i ↔ i ∈ G j) ∧ (∀ i, i ∉ G i) ∧
      (∑ i, #(G i)) = 2*m ∧ #(squares G) = 8*c}

theorem cycleSpectrum_iff {n m c : ℕ} : c ∈ cycleSpectrum n m ↔
    ∃ H : Board (Fin n) (Fin n), Plain H ∧ marks H = 2*(m:ℤ) ∧ copies H = c := by
  constructor
  · rintro ⟨H,hs,hd,hm,hc⟩
    refine ⟨H,⟨sym_of_mem (fun i j => (hs j i).mp),hd⟩,?_,?_⟩
    · unfold marks; exact_mod_cast hm
    · unfold copies; omega
  · rintro ⟨H,h,hm,rfl⟩
    refine ⟨H,fun _ _ => sym_mem h.sym,h.diag,?_,?_⟩
    · unfold marks at hm; exact_mod_cast hm
    · exact_mod_cast full_count h

lemma nat_excess {v t : ℕ} (h4 : 2 ∣ (v:ℤ)) :
    2*(((v*(v+1)^2/2+2+t:ℕ):ℤ)) = target v+4+2*(t:ℤ) := by
  have := target_nat v h4
  omega

lemma range_fit {v t : ℕ} (hu : 1 ≤ v) (ht : 40*(t+1).choose 2 ≤ v) : t+1 ≤ v := by
  have hm := pairs_nat (t+1)
  rw [Nat.cast_add,Nat.cast_one,pairs] at hm
  by_cases hz : t=0
  · omega
  have hc : (t:ℤ) ≤ ((t+1).choose 2:ℤ) := by
    have hh : 1 ≤ (t:ℤ) := by omega
    nlinarith
  omega

theorem excess_field (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {v t : ℕ} (r : Arith v) (hF : Fintype.card F = v) (ht : t+1 ≤ v) :
    (t+1).choose 2 ∈ cycleSpectrum (v^2+v+2) (v*(v+1)^2/2+2+t) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:= (univ : Finset F)) (n:=t+1)
    (by rw [card_univ,hF]; exact ht)
  have he : Affine.ord F = (v:ℤ) := by simp [Affine.ord,hF]
  obtain ⟨a,hm,hc⟩ := Affine.many_edges (by rw [he]; exact r) S
  rw [he,hs,Nat.cast_add,Nat.cast_one] at hm
  have hv : Fintype.card (Option (Affine.Point F)) = v^2+v+2 := by
    have hi := Affine.card_point F
    rw [he] at hi
    have hj : (Fintype.card (Option (Affine.Point F)):ℤ) = (v:ℤ)^2+v+2 := by
      rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,hi]; omega
    exact_mod_cast hj
  let e := Fintype.equivFinOfCardEq hv
  refine cycleSpectrum_iff.mpr ⟨_,transport_plain e a,?_,?_⟩
  · rw [transport_count,hm,nat_excess r.even]; ring
  · rw [transport_copies,hc,hs]

theorem excess_lower {v t c : ℕ} (r : Arith v)
    (hc : c ∈ cycleSpectrum (v^2+v+2) (v*(v+1)^2/2+2+t)) :
    v ≤ 40*c ∨ (t+1).choose 2 ≤ c := by
  obtain ⟨H,h,hm,rfl⟩ := cycleSpectrum_iff.mp hc
  rw [nat_excess r.even] at hm
  have sz : (Fintype.card (Fin (v^2+v+2)):ℤ)=(v:ℤ)^2+v+2 := by simp
  rcases supersaturation r sz h hm with h1|h1
  · exact Or.inl (by omega)
  · exact Or.inr h1

/-- The extremal number and a simultaneous sharp supersaturation range.
No labelled graph or finite field is supplied as a hypothesis. -/
theorem he_ma_yang_excess :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2:ℕ)^a
      let n := q^2+q+2
      let m := q*(q+1)^2/2+2
      IsGreatest (edgeSpectrum n) m ∧
      (∀ t c : ℕ, c ∈ cycleSpectrum n (m+t) → q ≤ 40*c ∨ (t+1).choose 2 ≤ c) ∧
      ∀ t : ℕ, 40*(t+1).choose 2 ≤ q →
        IsLeast (cycleSpectrum n (m+t)) ((t+1).choose 2) := by
  classical
  obtain ⟨a₀,h⟩ := for_powers
  refine ⟨max 1 a₀,?_⟩
  intro a ha
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 2 a) = 2^a := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 a (by omega)]
  have r := h a (by omega)
  refine ⟨via_field (GaloisField 2 a) r hF,fun _ _ h => excess_lower r h,?_⟩
  intro t ht
  have hp : 1 ≤ (2:ℕ)^a := Nat.two_pow_pos a
  refine ⟨excess_field (GaloisField 2 a) r hF (range_fit hp ht),?_⟩
  intro c hc
  have h₁ := excess_lower r hc
  change 40*(t+1).choose 2 ≤ 2^a at ht
  omega


end
end HMY
