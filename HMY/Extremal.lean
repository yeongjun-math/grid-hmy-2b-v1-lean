module

public import HMY.Dyadic

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def noFour (G : Board X X) : Prop :=
  ∀ i j k l, j ∈ G i → k ∈ G j → l ∈ G k → i ∈ G l →
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l

lemma free_iff (hs : dual G = G) (hn : ∀ i, i ∉ G i) : Free G ↔ noFour G := by
  constructor
  · intro h i j k l hij hjk hkl hli
    by_cases he : i = k
    · exact Or.inr (Or.inl he)
    have hh := h.rect he hij ((sym_mem hs).mp hli) ((sym_mem hs).mp hjk) hkl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))
  · intro h
    apply free_of_rect
    intro i k j l hik hjl hij hil hkj hkl
    rcases h i j k l hij ((sym_mem hs).mp hkj) hkl ((sym_mem hs).mp hil) with e|e|e|e|e|e
    · subst j; exact hn i hij
    · exact hik e
    · subst l; exact hn i hil
    · subst j; exact hn k hkj
    · exact hjl e
    · subst l; exact hn k hkl

/-- Edge counts on n labelled points. The last equality counts both orientations. -/
def edgeSpectrum (n : ℕ) : Set ℕ :=
  {m | ∃ G : Fin n → Finset (Fin n),
    (∀ i j, j ∈ G i ↔ i ∈ G j) ∧ (∀ i, i ∉ G i) ∧ noFour G ∧
      (∑ i, #(G i)) = 2*m}

lemma spectrum_iff {n m : ℕ} : m ∈ edgeSpectrum n ↔
    ∃ G : Board (Fin n) (Fin n), Simple G ∧ marks G = 2*(m:ℤ) := by
  constructor
  · rintro ⟨G,hs,hn,hf,he⟩
    have hd : dual G = G := sym_of_mem fun i j => (hs j i).mp
    refine ⟨G,⟨hd,hn,(free_iff hd hn).mpr hf⟩,?_⟩
    unfold marks
    exact_mod_cast he
  · rintro ⟨G,g,he⟩
    refine ⟨G,fun _ _ => sym_mem g.sym,g.diag,(free_iff g.sym g.diag).mp g.free,?_⟩
    unfold marks at he
    exact_mod_cast he

lemma target_nat (q : ℕ) (h : 2 ∣ (q:ℤ)) :
    2*((((q*(q+1)^2/2 + 2) : ℕ)) : ℤ) = target q + 4 := by
  obtain ⟨k,hk⟩ := h
  have hv : target q = 2*(k*((q:ℤ)+1)^2) := by unfold target; rw [hk]; ring
  have he : ((q*(q+1)^2 : ℕ) : ℤ) = target q := by simp [target]
  omega

theorem via_field (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {u : ℕ} (hr : Arith u) (hF : Fintype.card F = u) :
    IsGreatest (edgeSpectrum (u^2 + u + 2)) (u*(u+1)^2 / 2 + 2) := by
  obtain ⟨g,sz,hm⟩ := Affine.lower F
  have ht := target_nat u hr.even
  constructor
  · have he : Affine.ord F = (u:ℤ) := by simp [Affine.ord,hF]
    rw [he] at sz hm
    have hc : Fintype.card (Option (Affine.Point F)) = u^2 + u + 2 := by exact_mod_cast sz
    let e := Fintype.equivFinOfCardEq hc
    exact spectrum_iff.mpr ⟨_,transport_simple e g,(transport_count e _).trans (hm.trans ht.symm)⟩
  · intro m hx
    obtain ⟨G,hg,he⟩ := spectrum_iff.mp hx
    have sz' : (Fintype.card (Fin (u^2+u+2)) : ℤ) = (u:ℤ)^2+u+1+1 := by simp; ring
    have hu := upper hr sz' hg
    change marks G ≤ target u + 4 at hu
    omega


end
end HMY
