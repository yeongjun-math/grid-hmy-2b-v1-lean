module

public import HMY.Ordinary
public import HMY.Insertion
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A : Board X Y}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- A simultaneous maximum over both sides. -/
def Peak (q : ℤ) (B : Board X Y) (i : X) : Prop :=
  (∀ j, f q B j ≤ f q B i) ∧ (∀ p, f q (dual B) p ≤ f q B i)

lemma absent_forced (hh : 0 ≤ h) {i : X} (hi : 0 < f q B i)
    {p : Y} (hp : p ∈ forced q h B i) : p ∉ B i := by
  intro hem
  have hv := (mem_filter.mp hp).2
  have hs : miss B i ∩ dual B p = ∅ := by
    by_contra hn
    obtain ⟨t,ht⟩ := ne_empty_iff_nonempty.mp hn
    exact not_missed hem (mem_dual.mp (mem_inter.mp ht).2) (mem_inter.mp ht).1
  have hb := fullR_le q B i p
  unfold r at hb
  rw [hs,card_empty] at hb
  omega

lemma forced_cost (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    (hh : 0 ≤ h) (hq : 3*deficit q B+h ≤ q)
    {i : X} (hi : 0 < f q B i) (hk : Peak q B i)
    {p : Y} (hp : p ∈ forced q h B i) :
    0 < f q (dual B) p ∧ h + deficit q B < r B i p := by
  have he : Fintype.card X = Fintype.card Y := by omega
  have ho := ordinary_size hB bd he i
  have sub : ordinary q B i ⊆ miss (dual B) p ∩ B i := by
    intro x hx
    exact mem_inter.mpr ⟨miss_comm.mp (forced_in hB sy hx hp),(mem_filter.mp hx).1⟩
  have hc := card_le_card sub
  have hd : (#(miss (dual B) p ∩ B i) : ℤ) = r (dual B) p i := by simp [r]
  have hh' : h + deficit q B < r (dual B) p i := by omega
  constructor
  · by_contra! hn
    have h0 := le_antisymm hn (bd.2 p)
    have md := degree hB.dual_free q h sy p
    rw [h0,mul_zero,add_zero] at md
    have hl := sum_le_def bd (dual B p)
    simp only [c,dual_dual] at md
    have hb : #(miss (dual B) p ∩ B i) ≤ #(miss (dual B) p) := card_le_card inter_subset_left
    omega
  · have hcmp := hk.2 p
    unfold f at hcmp
    have ht := two_ways hB (absent_forced hh hi hp)
    omega

lemma forced_path_bound (hB : Free B) (bd : Bounded q B)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    {i : X} {p : Y} (hip : p ∉ B i) (hg : h + deficit q B < r B i p) :
    paths B i p ≤ J q B i := by
  rw [← paths_dual]
  unfold paths J
  rw [dual_dual,inter_comm (B i),card_inter_sum]
  apply sum_le_sum
  intro x hx
  have hpx : p ≠ x := fun e => hip (e.symm ▸ hx)
  have hc := hB.dual_free _ _ hpx
  split
  next => omega
  next hn =>
    have hz := le_antisymm (not_lt.mp (mt mem_thin.mpr hn)) (bd.2 x)
    by_contra! hpos
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(dual B p ∩ dual B x) by omega)
    obtain ⟨hyp,hyx⟩ := mem_inter.mp hy
    have hh := connector hB bd sy hip hx (mem_dual.mp hyx) (mem_dual.mp hyp)
    rw [hz,zero_mul] at hh
    omega

lemma forced_budget (bd : Bounded q B)
    (he : Fintype.card X = Fintype.card Y)
    (hh : 0 ≤ h) {i : X} (hi : 0 < f q B i) {m : ℤ}
    (hm : ∀ p ∈ forced q h B i, m ≤ f q (dual B) p) :
    J q B i + (#(forced q h B i) : ℤ)*m ≤ deficit q B := by
  have hsub : Disjoint (B i) (forced q h B i) :=
    disjoint_left.mpr fun _ hx hp => absent_forced hh hi hp hx
  have hj : J q B i ≤ ∑ p ∈ B i, f q (dual B) p := thin_count bd.dual_bd _
  have hl := sum_le_def bd.dual_bd (B i ∪ forced q h B i)
  rw [sum_union hsub,deficit_dual q B he] at hl
  have hs := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hs
  exact (add_le_add hj hs).trans hl

lemma forced_zero (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    (hh : 0 ≤ h) (hq : 3*deficit q B+h ≤ q)
    (hq' : deficit q B+h^2+2*h+2 ≤ q)
    {i : X} (hi : 0 < f q B i) (hk : Peak q B i) :
    ∃ p, p ∉ B i ∧ 0 < f q (dual B) p ∧ paths B i p = 0 := by
  have he : Fintype.card X = Fintype.card Y := by omega
  have maj := forced_majority hB bd sx sy hh hq hq' hi
  have hP := card_pos.mp (show 0 < #(forced q h B i) by omega)
  obtain ⟨p,hp,hm⟩ := exists_min_image (forced q h B i) (f q (dual B)) hP
  have hip := absent_forced hh hi hp
  obtain ⟨hfp,hr⟩ := forced_cost hB bd sx sy hh hq hi hk hp
  refine ⟨p,hip,hfp,?_⟩
  apply le_antisymm _ (paths_nn _ _ _)
  by_contra! hn
  obtain ⟨x,y,hix,hyx,hyp⟩ := has_path.mp hn
  have hu := connector hB bd sy hip hix hyx hyp
  have hpq := forced_path_bound hB bd sy hip hr
  have hm' := forced_budget bd he hh hi hm
  have hmx := mul_le_mul_of_nonneg_right (hk.2 x) hfp.le
  have hm'' := mul_le_mul_of_nonneg_right
    (show f q B i + 1 ≤ 2 * (#(forced q h B i) : ℤ) by omega) hfp.le
  have hJ : 0 ≤ J q B i := Int.natCast_nonneg _
  have hpath : q+1 = r B i p + f q (dual B) p + paths B i p := by
    rw [paths_eq hB hip]
    unfold f
    ring
  nlinarith

lemma positive_witness (hp : 0 < deficit q B) :
    ∃ i, 0 < f q B i := by
  by_contra! hn
  have he : deficit q B ≤ 0 := sum_nonpos fun i _ => hn i
  omega

/-- Without choosing an orientation in advance, a safe cell exists between two deficient labels. -/
theorem safe_cell (hB : Free B) (bd : Bounded q B)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+h)
    (sy : (Fintype.card Y : ℤ) = q^2+q+1+h)
    (hh : 0 ≤ h) (hq : 3*deficit q B+h ≤ q)
    (hq' : deficit q B+h^2+2*h+2 ≤ q) (hpos : 0 < deficit q B) :
    ∃ i p, p ∉ B i ∧ 0 < f q B i ∧ 0 < f q (dual B) p ∧ paths B i p = 0 := by
  have he : Fintype.card X = Fintype.card Y := by omega
  have hd := deficit_dual q B he
  obtain ⟨u,hu⟩ := positive_witness hpos
  obtain ⟨v,hv⟩ := positive_witness (B := dual B) (q := q) (by omega)
  obtain ⟨i,_,mi⟩ := exists_max_image univ (f q B) ⟨u,mem_univ _⟩
  obtain ⟨x,_,mx⟩ := exists_max_image univ (f q (dual B)) ⟨v,mem_univ _⟩
  rcases le_total (f q (dual B) x) (f q B i) with hmax|hmax
  · have hk : Peak q B i :=
      ⟨fun j => mi j (mem_univ _), fun p => (mx p (mem_univ _)).trans hmax⟩
    have hi := hu.trans_le (mi u (mem_univ _))
    obtain ⟨p,hp,hfp,hz⟩ := forced_zero hB bd sx sy hh hq hq' hi hk
    exact ⟨i,p,hp,hi,hfp,hz⟩
  · have hk : Peak q (dual B) x := by
      unfold Peak
      rw [dual_dual]
      exact ⟨fun p => mx p (mem_univ _), fun j => (mi j (mem_univ _)).trans hmax⟩
    have hx := hv.trans_le (mx v (mem_univ _))
    obtain ⟨j,hj,hfj,hz⟩ := forced_zero hB.dual_free bd.dual_bd sy sx hh
        (by omega) (by omega) hx hk
    rw [dual_dual] at hfj
    rw [paths_dual] at hz
    exact ⟨j,x,mt mem_dual.mpr hj,hfj,hx,hz⟩

end
end HMY
