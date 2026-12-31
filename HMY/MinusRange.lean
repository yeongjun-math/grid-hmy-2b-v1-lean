module

public import HMY.OrderMinus
public import HMY.TwoLinear
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q : Board X X} {w t : ℤ} {u : X}

lemma copies_embed {D : Board Y Y} (e : X → Y) (he : Function.Injective e)
    (h : ∀ i j, e j ∈ D (e i) ↔ j ∈ G i)
    (dest : ∀ i j, j ∈ D i → ∃ x, e x = i) : copies G = copies D := by
  unfold copies
  congr 1
  let z (p : Quad X) : Quad Y := (e p.1, e p.2.1, e p.2.2.1, e p.2.2.2)
  have hz (i j k l : X) : z (i,j,k,l) ∈ squares D ↔ (i,j,k,l) ∈ squares G := by
    simp only [z,in_squares,around,h,ne_eq,he.eq_iff]
  apply card_bij (fun p _ => z p)
  · rintro ⟨i,j,k,l⟩ hp; exact (hz _ _ _ _).mpr hp
  · rintro ⟨i,j,k,l⟩ _ ⟨a,b,c,d⟩ _ ht
    simpa only [z, Prod.mk.injEq,he.eq_iff] using ht
  · rintro ⟨i,j,k,l⟩ hp
    obtain ⟨a,b,c,d,_⟩ := in_squares.mp hp
    obtain ⟨i',rfl⟩ := dest _ _ a
    obtain ⟨j',rfl⟩ := dest _ _ b
    obtain ⟨k',rfl⟩ := dest _ _ c
    obtain ⟨l',rfl⟩ := dest _ _ d
    exact ⟨(i',j',k',l'),(hz _ _ _ _).mp hp,rfl⟩

lemma copies_isolated (G : Board X X) : copies (addPoint G ∅) = copies G := by
  symm
  apply copies_embed some (Option.some_injective _) (fun _ _ => point_ss)
  rintro (_|i) j h
  · simp at h
  · exact ⟨i,rfl⟩

lemma copies_isolated_away (hu : G u = ∅) : copies (away G u) = copies G := by
  apply copies_embed Subtype.val Subtype.val_injective (fun _ _ => away_mem.symm)
  intro i j hj
  have hn : i ≠ u := by intro h; subst i; simp [hu] at hj
  exact ⟨⟨i,hn⟩,rfl⟩

theorem punctured_equality (r : Arith q) (d : Window q w t) (g : Plain G)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) (hu : G u = ∅)
    (hm : marks G = target q - 2*q + 2*t) (hc : (copies G:ℤ) ≤ t*(q-1)) :
    (copies G:ℤ) = t*(q-1) ∧ ∃ Q B, PlaneData q Q B ∧ u ∈ loops B ∧
      marks Q = target q ∧ Paid q (target q-2*q) t G (mute Q u) := by
  have hq := r.large.base
  have ht := d.nonneg
  obtain ⟨K,k,en,hl⟩ := d.removal (h := 0) g (by decide) (by decide) (by omega)
    (by omega) (by linarith only [hc,ht])
  have he := Removal.loss_marks en
  have hk : K u = ∅ := Subset.antisymm ((en u).trans hu.le) (empty_subset _)
  obtain ⟨Q,p,hK⟩ := punctured_stability k r sz hk (by omega)
  obtain ⟨B,b⟩ := PlaneData.ofPolar p r
  have hv := loss_tri G K (mute Q u)
  rw [loss_enlarge hK] at hv
  obtain ⟨ha,hb,hc⟩ := price_puncture r g b hu hm (by omega) hc
  exact ⟨hc.exactCount,Q,B,b,ha,hb,hc⟩

theorem minus_linear (r : Arith q) (d : Window q w t) (g : Plain G)
    (sz : (Fintype.card X:ℤ) = q^2+q) (hm : marks G = target q - 2*q + 2*t) :
    t*(q-1) ≤ (copies G:ℤ) := by
  have hsz : (Fintype.card (Option X):ℤ) = q^2+q+1 := by
    rw [Fintype.card_option,Nat.cast_add,sz]; omega
  by_contra! hh
  have he := punctured_equality r d (add_plain g ∅) hsz (add_isolated G)
    (by rwa [add_isolated_marks]) (by rw [copies_isolated]; exact hh.le)
  exact hh.ne (by rw [← copies_isolated G]; exact he.1)

theorem punctured_matching (p : PlaneData q Q B) (hu : u ∈ loops B)
    {t : ℕ} (ht : 2*(t:ℤ) ≤ q) :
    ∃ H, Plain H ∧ H u = ∅ ∧ marks H = marks Q - 2*q + 2*(t:ℤ) ∧
      (copies H:ℤ) = (t:ℤ)*(q-1) := by
  let S := (loops B).erase u
  have g := p.l.simple.muted u
  have hi (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ mute Q u x) : y ∉ S :=
    fun h => p.l.none_absolute (mem_erase.mp hx).2 (mem_mute.mp hy).1 (mem_erase.mp h).2
  have hp (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (hn : x ≠ y) :
      paths (mute Q u) x y = q-1 := by
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    obtain ⟨hy',hy⟩ := mem_erase.mp hy
    have hh : y ∉ Q x := fun he => p.l.none_absolute hx he hy
    exact le_antisymm ((path_mono g.plain p.l.simple.plain (mute_en Q u) _ _).trans
      (p.both_absolute hn hx hy).le) (p.punctured_abs hu hx' hy' hn hh)
  have he : 2*t ≤ #S := by
    have := p.absolute_lower
    have := card_erase_add_one hu
    unfold S
    omega
  obtain ⟨H,h,m,hc⟩ := build_matching g.plain hi he
  have h1 := mute_count p.l.simple u
  rw [p.abs_degree hu] at h1
  refine ⟨H,h,?_,by omega,m.tariff g h (by omega) hi hp⟩
  rw [m.fixed (notMem_erase _ _),mute_self]

end
end HMY
