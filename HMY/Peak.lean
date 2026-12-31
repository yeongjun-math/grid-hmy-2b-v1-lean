module

public import HMY.NoMiddle

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def retained (q K : ℤ) (B : Board X X) (i : X) :=
  (pool q B i).filter fun p => K*posW q B p ≤ 100*q
def removeAt (q K : ℤ) (B : Board X X) (i : X) :=
  ((B i).filter fun x => K < 10000*posW q B x) ∪
  ((B i).filter fun x => q < 50*(cp q B x-K))
def quiet (q K : ℤ) (B : Board X X) (i : X) :=
  (retained q K B i).filter fun p => 50*cp q B p < q
def crowd (q K : ℤ) (B : Board X X) (i : X) :=
  retained q K B i \ quiet q K B i

namespace PeakAt
variable {K : ℤ} {i : X} (t : PeakAt q K B i) (a : Sparse q h G B)
include t a

lemma large_K : 10^90 ≤ K := by
  have ht := peak_big a t
  by_contra! he
  nlinarith only [a.w.base,t.pos,he,ht]

lemma retained_bd : 95*K ≤ 100*(#(retained q K B i) : ℤ) := by
  have hk := t.large_K a
  have hq := a.w.base
  have ht := a.supply (i := i) (by have := t.att; omega)
  have hu (x : X) (hx : x ∈ pool q B i \ retained q K B i) : 100*q ≤ K * posW q B x := by
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    by_contra! h
    exact hh (mem_filter.mpr ⟨hx,h.le⟩)
  have hv := count_at (pos_nn q B) (by omega : 0 ≤ K) hu
  change _ ≤ K * plusMass q B at hv
  have hm : 1000*(#(pool q B i \ retained q K B i) : ℤ) ≤ 31*K := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < q)
    linarith only [hv,show 0 ≤ K*q by positivity,mul_le_mul_of_nonneg_left a.e.P (by omega : 0 ≤ K)]
  have := cut_bound (pool q B i) (retained q K B i)
  have := t.att
  omega

lemma remove_bd : 10000*(#(removeAt q K B i) : ℤ) ≤ K := by
  let T := (B i).filter fun x => K < 10000*posW q B x
  let U := (B i).filter fun x => q < 50*(cp q B x-K)
  have hk := t.large_K a
  have hq := a.w.base
  have hs := peak_big a t
  have ht : 20000*(#T : ℤ) ≤ K := by
    have hc := count_at (s := T) (pos_nn q B) (a := K) (by decide : (0:ℤ) ≤ 10000)
      (fun _ h => (mem_filter.mp h).2.le)
    change _ ≤ 10000 * plusMass q B at hc
    apply le_of_mul_le_mul_right _ (by omega : 0 < K)
    linarith only [hc,a.e.P,hs,hq]
  have hu : (#U : ℤ) ≤ 151 := by
    have hw := isum_lo (s := U) (w := fun x => 50*(cp q B x-K)) (a := q)
      (fun _ h => (mem_filter.mp h).2.le)
    rw [← mul_sum] at hw
    have hh := mass_sub a.e.free a.e.sym q i (s := U) (filter_subset _ _)
    rw [posW,t.att,max_eq_left (by omega : 0 ≤ K)] at hh
    apply le_of_mul_le_mul_right _ (by omega : 0 < q)
    linarith only [hw,hh,a.e.P,hq]
  have := card_union_le T U
  change 10000*(#(T ∪ U) : ℤ) ≤ K
  omega

lemma quiet_bd : (#(quiet q K B i) : ℤ) ≤ 101*(#(removeAt q K B i) : ℤ) := by
  have hk := t.large_K a
  have hq := a.w.base
  have hs := peak_big a t
  have hv := a.e.pos i
  rw [posW,t.att,max_eq_left (by omega : 0 ≤ K)] at hv
  apply a.local_change (i := i)
  · intro h
    exact (mem_pool.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
  · exact fun p h => a.pool_blank (mem_filter.mp (mem_filter.mp h).1).1
  · intro p hp z hz hn
    obtain ⟨hp,hpc⟩ := mem_filter.mp hp
    obtain ⟨hz,hzc⟩ := mem_filter.mp hz
    obtain ⟨hp,hpw⟩ := mem_filter.mp hp
    obtain ⟨hz,hzw⟩ := mem_filter.mp hz
    apply a.no_join hp hz hn
    have he : 1000*(posW q B p*posW q B z) ≤ q := by
      have h1 := mul_le_mul hpw hzw (mul_nonneg (by omega) (pos_nn q B z)) (by omega)
      have h2 := mul_le_mul_of_nonneg_right hs.le (mul_nonneg (pos_nn q B p) (pos_nn q B z))
      apply le_of_mul_le_mul_left _ (by omega : 0 < q)
      linarith only [h1,h2,sq_nonneg q]
    have := a.e.card_lo i
    omega
  · intro p hp x hx he y
    obtain ⟨hp,hpc⟩ := mem_filter.mp hp
    obtain ⟨hp,hpw⟩ := mem_filter.mp hp
    simp only [removeAt,mem_union,mem_filter,hx,true_and,not_or,not_lt] at he
    apply a.no_walk hp hx
    have ht := mul_le_mul_of_nonneg_right he.1 (pos_nn q B p)
    linarith only [ht,he.2,hpw,hpc,hv,hq]

lemma crowd_bd : 9*K ≤ 10*(#(crowd q K B i) : ℤ) := by
  have := t.retained_bd a
  have := t.remove_bd a
  have := t.quiet_bd a
  have := cut_bound (retained q K B i) (quiet q K B i)
  have := t.pos
  unfold crowd
  omega

lemma shared_point :
    ∃ w, w ≠ i ∧ q ≤ 10^6*posW q B w ∧
      q ≤ 10^13*(#(B w ∩ pool q B i) : ℤ) := by
  let Z := heavy q (10^6) B
  let U := (crowd q K B i).filter fun p => B p ∩ Z = ∅
  let T := crowd q K B i \ U
  have hc (p : X) (hp : p ∈ crowd q K B i) : p ∈ pool q B i ∧ q ≤ 50*cp q B p := by
    obtain ⟨hp,hh⟩ := mem_sdiff.mp hp
    exact ⟨(mem_filter.mp hp).1,not_lt.mp (fun h => hh (mem_filter.mpr ⟨hp,h⟩))⟩
  have hu : #U < 200 := by
    apply a.e.few_cp_small (fun p hp => (hc p (mem_filter.mp hp).1).2)
    intro p hp x hx
    by_contra! he
    exact disj_at (mem_filter.mp hp).2 hx (mem_heavy.mpr he.le)
  have ht : 8*K ≤ 10*(#T : ℤ) := by
    have := t.crowd_bd a
    have := cut_bound (crowd q K B i) U
    have := t.pos
    unfold T
    omega
  have pick (p : X) (hp : p ∈ T) : ∃ w, w ∈ B p ∩ Z := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact ne_empty_iff_nonempty.mp (fun he => hn (mem_filter.mpr ⟨hp,he⟩))
  obtain ⟨z,hz⟩ := joint_choice _ pick
  have hk := t.large_K a
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #T by omega)
  have hqk : q ≤ 10^6*K := by
    have := mem_heavy.mp (mem_inter.mp (hz p hp)).2
    have := t.cap (z p)
    omega
  have hh : (#Z : ℤ) ≤ 4*10^6 := a.e.heavy_bd (by decide)
  have hq := a.w.base
  have hf : (#Z : ℤ) * (q / 10^13) < (#T : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ q/10^13 by omega)
    omega
  obtain ⟨w,hw,hw'⟩ := fiber_size z (fun p hp => (mem_inter.mp (hz p hp)).2) hf
  have hsub : (T.filter fun p => z p = w) ⊆ B w ∩ pool q B i := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hy := (mem_inter.mp (hz p hp)).1
    rw [he] at hy
    exact mem_inter.mpr ⟨(sym_mem a.e.sym).mp hy, (hc p (mem_sdiff.mp hp).1).1⟩
  have := card_le_card hsub
  refine ⟨w,?_,mem_heavy.mp hw,by omega⟩
  intro he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(B w ∩ pool q B i) by omega)
  obtain ⟨hx,hh⟩ := mem_inter.mp hx
  exact a.pool_blank hh (he ▸ hx)
end PeakAt


end
end HMY
