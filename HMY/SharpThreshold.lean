module

public import HMY.SharpStability

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {Q H : Board X X} {u y p : X}

lemma star_bad (b : PlaneData q Q B) (hu : u ∈ loops B) (hy : y ∈ loops B) (hne : y ≠ u)
    (hp : p ∈ Q y) (hn : p ∉ Q u) :
    ∃ H : Board X X, Simple H ∧ marks H = marks Q-2*q+4 ∧ (#(H p):ℤ) = q+2 := by
  have g := b.l.simple
  have m := g.muted u
  have hpy := g.ne hp
  have hpu : p ≠ u := fun e => b.l.none_absolute hy hp (e.symm ▸ hu)
  let T : Finset X := {y,p}
  let A := mute Q u
  let H := starOn A u T
  have ht : Packing A T := by
    have hd : A y ∩ A p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      exact b.l.no_triangle hy hp (mute_en _ _ _ h₁) (mute_en _ _ _ h₂)
    intro x hx z hz h
    simp only [T,mem_insert,mem_singleton] at hx hz
    rcases hx with rfl|rfl <;> rcases hz with rfl|rfl
    · exact False.elim (h rfl)
    · exact hd
    · rw [inter_comm]; exact hd
    · exact False.elim (h rfl)
  have ha : A u = ∅ := mute_self _ _
  have hh : Simple H := star_simple m ha (by simp [T,hne.symm,hpu.symm]) ht
  refine ⟨H,hh,?_,?_⟩
  · have he := mute_count hh u
    have hc : (#(H u):ℤ) = 2 := by
      rw [show H u = T from star_new ha]
      simp [T,hpy.symm]
    have hm : mute H u = A := (star_mute _ _ _).trans (mute_id m ha)
    have hm' : marks A = marks Q-2*q := by rw [show A = mute Q u from rfl,mute_count g,b.abs_degree hu]
    rw [hm,hc] at he
    omega
  · have no : u ∉ Q p := fun h => hn (g.flip h)
    have he : H p = insert u (Q p) := by
      ext x
      simp only [H,A,mem_starOn,mem_mute,mem_insert,T,mem_singleton,hpu]
      grind
    have hd := b.degree_point p
    rw [ite_eq_right (b.l.none_absolute hy hp)] at hd
    rw [he,card_insert_of_notMem no]
    omega

lemma sharp_example (b : PlaneData q Q B) (hc : marks Q = target q) :
    ∃ H : Board X X, Simple H ∧ marks H = target q-2*q+4 ∧ ∃ p, (#(H p):ℤ) = q+2 := by
  have hq := b.large
  have hh := b.absolute_lower
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #(loops B) by omega)
  have := card_erase_add_one hu
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #((loops B).erase u) by omega)
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have ht : ¬Q y ⊆ Q u := by
    intro hs
    have hf := b.l.simple.free y u hne
    rw [inter_eq_left.mpr hs] at hf
    have := b.abs_degree hy
    omega
  obtain ⟨p,hp,hn⟩ := not_subset.mp ht
  obtain ⟨H,h,hm,hd⟩ := star_bad b hu hy hne hp hn
  exact ⟨H,h,hm.trans (by rw [hc]),p,hd⟩

/-- The least edge count forcing a unique labelled polarity host. -/
def stabilitySet (v : ℕ) : Set ℕ :=
  {m | ∀ H : Board (Fin (v^2+v+1)) (Fin (v^2+v+1)), Simple H →
    2*(m:ℤ) ≤ marks H → ∃! Q, Polar v Q ∧ Enlarge H Q}

theorem sharp_field (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {v : ℕ} (r : Arith v) (hF : Fintype.card F = v) :
    IsLeast (stabilitySet v) (v*(v+1)^2/2-v+3) := by
  constructor
  · intro H h hm
    rw [nats_minus r] at hm
    exact sharp_stability h r (by simp) (by omega)
  · intro m hh
    have hv : Affine.ord F = (v:ℤ) := by simp [Affine.ord,hF]
    have p : Polar v (Affine.base F) := by rw [← hv]; exact Affine.polar F
    obtain ⟨B,b⟩ := PlaneData.ofPolar p r
    obtain ⟨H,h,he,x,hx⟩ := sharp_example b (by rw [Affine.base_count,hv])
    have hs : Fintype.card (Affine.Point F) = v^2+v+1 := by exact_mod_cast p.sz
    let e := Fintype.equivFinOfCardEq hs
    by_contra! hn
    have hl : 2*(m:ℤ) ≤ marks (transport e H) := by
      rw [transport_count,he]
      have := nats_minus (t := 3) r
      omega
    obtain ⟨P,⟨a,ha⟩,_⟩ := hh _ (transport_simple e h) hl
    have h1 := card_le_card (ha (e x))
    rw [transport,e.symm_apply_apply,card_image_of_injective _ e.injective] at h1
    have := a.max_deg (e x)
    omega

theorem sharp_threshold :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      let q := (2:ℕ)^a
      IsLeast (stabilitySet q) (q*(q+1)^2/2-q+3) := by
  classical
  obtain ⟨a₀,ha⟩ := arith_powers
  refine ⟨a₀,?_⟩
  intro a h
  obtain ⟨r,h₁,_⟩ := ha a h
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  have hf : Fintype.card (GaloisField 2 a) = 2^a := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 a (by omega)]
  exact sharp_field _ r hf

end
end HMY
