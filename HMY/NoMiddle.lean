module

public import HMY.SmallScale

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def meetRel (B : Board X X) (i j : X) : Prop := B i ∩ B j ≠ ∅

lemma meet_flip (B : Board X X) (i j : X) (h : meetRel B i j) : meetRel B j i := by
  unfold meetRel
  rwa [inter_comm]

namespace SmallScale
variable {K : ℤ} (a : SmallScale q h K G B)
include a

lemma clique_bd {T : Finset X} (ht : T ⊆ middle q K B) (hu : Uniform (meetRel B) T) :
    #T < 10^16 := by
  by_contra! h
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  let U (i : X) := pool q B i ∩ middle q K B
  have hv := overlap U s (b := 10^13) (by decide) (by
    intro i hi j hj hij
    obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp (hu i (hs hi) j (hs hj) hij)
    have he := a.shared_bound hij (mem_inter.mp hy).1 (mem_inter.mp hy).2
    have := card_le_card (inter_subset_inter (show U i ⊆ pool q B i from inter_subset_left)
      (show U j ⊆ pool q B j from inter_subset_left))
    omega)
  have h₁ : s.biUnion U ⊆ middle q K B := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp he).2
  have h₂ := isum_lo (w := fun i => 32*10^12 * (#(U i) : ℤ)) (s := s) (a := K)
    (fun i hi => a.many_middle (ht (hs hi)))
  rw [← mul_sum,hc] at h₂
  rw [hc] at hv
  have := card_le_card h₁
  have := a.middle_bd
  have hx : 10^90 ≤ K := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #s by omega)
    have hq := (a.hit (ht (hs hi))).1
    by_contra! hn
    nlinarith only [hq,a.s.w.base,a.base,hn]
  omega

lemma local_bd (i : X) : #(B i ∩ middle q K B) < 10^16 := by
  apply a.clique_bd inter_subset_right
  intro x hx y hy _
  have h1 := (sym_mem a.s.e.sym).mp (mem_inter.mp hx).1
  have h2 := (sym_mem a.s.e.sym).mp (mem_inter.mp hy).1
  exact ne_empty_iff_nonempty.mpr ⟨i,mem_inter.mpr ⟨h1,h2⟩⟩

theorem impossible {i : X} (hi : f q B i = K) : False := by
  have hk := a.base
  have hm := a.middle_supply (i := i) (by omega)
  have hq := a.s.w.base
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(pool q B i ∩ middle q K B) by omega)
  have hkq := (a.hit (mem_inter.mp hj).2).1
  have hb : 10^6 * (squareRam : ℤ) ≤ 4*K := by
    by_contra! hh
    have ht : (4*K)^2 < (10^6*(squareRam : ℤ))^2 := by nlinarith
    linarith only [a.s.w.sq_bound,hkq,ht]
  let T := (pool q B i ∩ middle q K B) \ busy q B
  have hs : squareRam ≤ #T := by
    have := a.busy_bd
    have ht : (#(pool q B i ∩ middle q K B) : ℤ) ≤ (#T : ℤ) + #(busy q B) := cut_bound _ _
    omega
  rcases ram_bound (10^16) (10^19) X (meetRel B) (meet_flip B) T hs with
    ⟨s,hsub,hc,hu⟩|⟨s,hsub,hc,hu⟩
  · have ht : s ⊆ middle q K B := hsub.trans (sdiff_subset.trans inter_subset_right)
    have := a.clique_bd ht hu
    omega
  · let E := (B i ∩ middle q K B) ∪ busy q B
    have hE : #E ≤ 10^16+200 := by
      have := a.local_bd i
      have := a.busy_bd
      have := card_union_le (B i ∩ middle q K B) (busy q B)
      unfold E
      omega
    have hp (p : X) (h : p ∈ s) : p ∈ pool q B i := (mem_inter.mp (mem_sdiff.mp (hsub h)).1).1
    have hn : (#s : ℤ) ≤ 101*(#E : ℤ) := by
      apply a.s.local_change (i := i)
      · exact fun he => (mem_pool.mp (hp i he)).1 rfl
      · exact fun p h => a.s.pool_blank (hp p h)
      · intro p h z g hn
        exact not_not.mp (hu p h z g hn)
      · intro p h x hx he y
        apply a.s.no_walk (hp p h) hx
        have h₁ := (mem_sdiff.mp (hsub h)).2
        simp only [E,mem_union,mem_inter,hx,true_and,middle,busy,mem_filter,mem_univ,
          not_or,not_le] at he
        simp only [busy,mem_filter,mem_univ,true_and,not_le] at h₁
        have h₂ : 16*(posW q B x * posW q B p) ≤ q := by
          linarith only [he.1,mul_le_mul_of_nonneg_left (a.cap p) (pos_nn q B x)]
        omega
    omega
end SmallScale

theorem peak_big {K : ℤ} {i : X} (a : Sparse q h G B) (t : PeakAt q K B i) :
    10^12*q < K^2 := by
  by_contra! hh
  exact SmallScale.impossible ⟨a,t.cap,t.pos,hh⟩ t.att


end
end HMY
