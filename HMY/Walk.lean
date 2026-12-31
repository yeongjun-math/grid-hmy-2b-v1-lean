module

public import HMY.Incidence

/-!
Reserve one row before subtracting the baseline contributions.
The cancellation is valid for signed deficits, so no maximum degree hypothesis
is needed. The cover and forcing statements use full rows only.
-/

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B : Board X Y}

omit [Fintype Y] in
lemma reserve {i t : X} {x : Y} (hix : x ∈ B i) :
    (if t ∈ miss B i then (1 : ℤ) else 0) ≤ r B t x := by
  split
  next ht =>
    have hh : i ∈ miss B t ∩ dual B x := mem_inter.mpr ⟨miss_comm.mp ht, mem_dual.mpr hix⟩
    have hp := card_pos.mpr (show (miss B t ∩ dual B x).Nonempty from ⟨_,hh⟩)
    unfold r
    omega
  next => exact r_nonneg _ _ _

omit [Fintype Y] in
lemma reserve_sum (i : X) {x p : Y} (hix : x ∈ B i) :
    r B i p ≤ ∑ t ∈ dual B p, r B t x := by
  unfold r at *
  rw [card_inter_sum]
  exact sum_le_sum fun _ _ => reserve hix

lemma baseline (hB : Free B) (q : ℤ) {i t : X} {x : Y}
    (hix : x ∈ B i) (htx : x ∉ B t) :
    (if t ∈ miss B i then (1 : ℤ) else 0) + f q B t ≤
      r B t x + min (f q B t) (f q (dual B) x + 1) := by
  have hr := reserve (t := t) hix
  have ht := two_ways hB htx
  have hn := r_nonneg (dual B) x t
  unfold f
  rw [add_comm (r B t x), ← sub_le_iff_le_add]
  apply le_min
  · omega
  · have hb : (if t ∈ miss B i then (1 : ℤ) else 0) ≤ 1 := by split <;> omega
    omega

lemma column_meeting (hB : Free B) (q h : ℤ)
    (size : (Fintype.card Y : ℤ) = q^2 + q + 1 + h)
    {i y : X} {x p : Y} (hip : p ∉ B i) (hix : x ∈ B i)
    (hyx : x ∈ B y) (hyp : p ∈ B y) :
    ∑ t ∈ dual B p, r B t x ≤ h + f q (dual B) x * f q (dual B) p +
      c q (dual B) x + c q (dual B) p - f q B y := by
  have hxp : x ≠ p := fun h => hip (h ▸ hix)
  have hh := meeting hB.dual_free q h size hxp (mem_dual.mpr hyx) (mem_dual.mpr hyp)
  rw [dual_dual] at hh
  omega

/-- Cancellation along i,x,y,p. No assumption that X = Y or that f ≥ 0. -/
theorem cancellation (hB : Free B) (q h : ℤ)
    (size : (Fintype.card Y : ℤ) = q^2 + q + 1 + h)
    {i y : X} {x p : Y} (hip : p ∉ B i) (hix : x ∈ B i)
    (hyx : x ∈ B y) (hyp : p ∈ B y) :
    r B i p ≤ h + f q (dual B) x * f q (dual B) p + c q (dual B) x +
      ∑ t ∈ (dual B p).erase y, min (f q B t) (f q (dual B) x + 1) := by
  have hp : y ∈ dual B p := mem_dual.mpr hyp
  have eq := hB.dual_free.meet_eq (show x ≠ p from fun h => hip (h ▸ hix))
    (mem_dual.mpr hyx) hp
  have step (t : X) (ht : t ∈ (dual B p).erase y) :
      (if t ∈ miss B i then (1 : ℤ) else 0) + f q B t ≤
        r B t x + min (f q B t) (f q (dual B) x + 1) := by
    obtain ⟨hty,htp⟩ := mem_erase.mp ht
    apply baseline hB q hix
    intro hm
    apply hty
    exact mem_singleton.mp (eq ▸ mem_inter.mpr ⟨mem_dual.mpr hm,htp⟩ : t ∈ ({y} : Finset X))
  have total := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib] at total
  have hh := column_meeting hB q h size hip hix hyx hyp
  have hA := sum_erase_add (dual B p) (fun t => if t ∈ miss B i then (1 : ℤ) else 0) hp
  have hF := sum_erase_add (dual B p) (f q B) hp
  have hR := sum_erase_add (dual B p) (fun t => r B t x) hp
  have he : c q (dual B) p = ∑ t ∈ dual B p, f q B t := by simp [c]
  rw [he] at hh
  have hr := reserve (t := y) hix
  unfold r at *
  rw [card_inter_sum]
  omega

def fullMiss (q : ℤ) (B : Board X Y) (i : X) :=
  (miss B i).filter (fun t => f q B t = 0)

def fullR (q : ℤ) (B : Board X Y) (i : X) (p : Y) : ℤ := #(fullMiss q B i ∩ dual B p)

omit [Fintype Y] in
lemma fullR_le (q : ℤ) (B : Board X Y) (i : X) (p : Y) : fullR q B i p ≤ r B i p := by
  unfold fullR fullMiss r
  exact Int.ofNat_le.mpr (card_le_card (inter_subset_inter (filter_subset _ _) (Subset.refl _)))

/-- The rows indexed by the missed columns cover every full row missing i. -/
theorem cover (hB : Free B) (q : ℤ) {i : X} {x : Y}
    (hix : x ∈ B i) (hx : f q (dual B) x = 0) :
    fullMiss q B i ⊆ (miss (dual B) x).biUnion (dual B) := by
  intro t ht
  obtain ⟨hm,hf⟩ := mem_filter.mp ht
  have hxt : x ∉ B t := fun e => not_missed hix e hm
  have he := two_ways hB hxt
  have hr := reserve (t := t) hix
  rw [ite_eq_left hm] at hr
  unfold f at hx hf
  unfold r at he hr
  rw [dual_dual] at he
  have hp : 0 < #(miss (dual B) x ∩ B t) := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hp
  exact mem_biUnion.mpr ⟨p,(mem_inter.mp hp).1,mem_dual.mpr (mem_inter.mp hp).2⟩

omit [Fintype Y] in
lemma inter_bound (hB : Free B) {S : Finset Y} {p : Y} (hp : p ∉ S) :
    #((S.biUnion (dual B)) ∩ dual B p) ≤ #S := by
  have hsub : S.biUnion (dual B) ∩ dual B p ⊆ S.biUnion (fun x => dual B x ∩ dual B p) := by
    intro t ht
    obtain ⟨h,htp⟩ := mem_inter.mp ht
    obtain ⟨x,hx,htx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨htx,htp⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ S, #(dual B x ∩ dual B p) := card_biUnion_le
    _ ≤ ∑ _x ∈ S, 1 := sum_le_sum fun x hx => hB.dual_free x p (fun e => hp (e ▸ hx))
    _ = _ := by simp

theorem forcing (hB : Free B) (q : ℤ) {i : X} {x p : Y}
    (hix : x ∈ B i) (hx : f q (dual B) x = 0)
    (hp : (#(miss (dual B) x) : ℤ) < fullR q B i p) :
    p ∈ miss (dual B) x := by
  by_contra hn
  have h := (card_le_card (inter_subset_inter (cover hB q hix hx) (Subset.refl (dual B p)))).trans
    (inter_bound hB hn)
  exact (not_lt_of_ge (Int.ofNat_le.mpr h)) hp

end
end HMY
