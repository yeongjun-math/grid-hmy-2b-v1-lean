module

public import HMY.Tight

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def gaps (q : ℤ) (B : Board X X) (i : X) := miss B i ∩ thin q B

namespace Tight
variable (a : Tight q h G B)
include a

lemma bd : Bounded q B := ⟨a.lo,by rw [a.e.sym]; exact a.lo⟩

lemma nonempty_walk {i p : X} (hn : p ∉ B i) : 0 < HMY.paths B i p := by
  by_cases he : i = p
  · subst p
    exact a.paths i hn
  · exact a.l.path a.ex hn he

lemma card_lower (i : X) : q - 10^7 ≤ (#(B i) : ℤ) := by
  have := a.hi i
  unfold posW f at this
  omega

lemma typical_row (i : X) :
    99*q ≤ 100*(#(good q B i (9*10^7)) : ℤ) := by
  obtain ⟨m,hm,hm',hc⟩ := a.e.good_size i (9*10^7)
  have hq := a.w.base
  have hJ := J_le_cp a.e.sym q i
  have hs := a.small i
  have ht := a.hi i
  have hu : m * (8*10^7) ≤ plusMass q B := by nlinarith only [hm,hm',ht]
  have := a.card_lower i
  have := a.e.P
  omega

lemma no_heavy_cover (i p : X) : fullR q B i p ≤ 9*10^7 := by
  by_contra! he
  have hn := fullR_blank (show 0 < fullR q B i p by omega)
  have hf := (a.e.lift_force he).trans (fullR_le q B p i)
  have ht := a.typical_row i
  have hu := a.e.rev hn
  obtain ⟨x,y,hix,hyx,hyp⟩ := has_path.mp (a.nonempty_walk hn)
  have hm := a.e.cancel hn hix hyx hyp
  have hlo := a.card_lower p
  have hhi := a.e.card_hi i
  have h₁ := a.small x
  have h₂ := a.small p
  have hl (z : X) : f q B z ≤ 10^7 := (le_max_left _ _).trans (a.hi z)
  have hb := mul_le_mul (hl x) (hl p) (a.lo p) (by decide : (0:ℤ) ≤ 10^7)
  have hq := a.w.base
  omega

lemma few_missed (i : X) : (#(fullMiss q B i) : ℤ) ≤ 10^16-2 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(good q B i (9*10^7)) by
    have := a.typical_row i
    have := a.w.base
    omega)
  obtain ⟨hi,hf,hh⟩ := mem_good.mp hx
  have hm := fullR_sum_bound a.e.free q hi (by rwa [a.e.sym])
  rw [a.e.sym] at hm
  have := hm.trans (isum_hi fun p _ => a.no_heavy_cover i p)
  omega

lemma gap_lo (i : X) : q * f q B i - 10^16 ≤ (#(gaps q B i) : ℤ) := by
  have hsub : (#(miss B i) : ℤ) ≤ (#(fullMiss q B i) : ℤ) + #(gaps q B i) := by
    apply cover_card
    intro j hj
    have := a.lo j
    simp only [fullMiss,mem_filter,hj,true_and,gaps,mem_inter,mem_thin]
    omega
  have := a.few_missed i
  have := c_nn a.bd i
  have := a.e.bot
  rw [degree a.e.free q h a.e.size] at hsub
  omega

lemma gap_pos {i : X} (hi : i ∈ thin q B) : q - 10^16 ≤ (#(gaps q B i) : ℤ) := by
  have hf : 1 ≤ f q B i := mem_thin.mp hi
  have hh := mul_le_mul_of_nonneg_left hf (by have := a.w.base; omega : 0 ≤ q)
  have := a.gap_lo i
  omega

lemma three_def (i : X) : f q B i ≤ 3 := by
  have ht := card_le_card (show gaps q B i ⊆ thin q B from inter_subset_right)
  have := a.gap_lo i
  have := a.e.thin_bd
  have hq := a.w.base
  by_contra! he
  have hh := mul_le_mul_of_nonneg_left (show 4 ≤ f q B i by omega) (by omega : 0 ≤ q)
  omega

lemma gap_est {i j y : X} (hne : i ≠ j) (hi : y ∈ B i) (hj : y ∈ B j) :
    (#(gaps q B i ∩ gaps q B j) : ℤ) ≤ 10 + cp q B i + cp q B j := by
  have ht := a.e.meet_bound hne hi hj
  have hh := mul_le_mul (a.three_def i) (a.three_def j) (a.lo j) (by decide : (0:ℤ) ≤ 3)
  have := a.lo y
  have := card_le_card (inter_subset_inter
    (show gaps q B i ⊆ miss B i from inter_subset_left)
    (show gaps q B j ⊆ miss B j from inter_subset_left))
  omega

lemma few_incident (y : X) : J q B y ≤ 3 := by
  rw [sym_J a.e.sym]
  by_contra! hh
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hij,hik,hil,hjk,hjl,hkl⟩ := four_card
    (s := B y ∩ thin q B) (by omega)
  have hs (x : X) : gaps q B x ⊆ thin q B := inter_subset_right
  have h₀ := four_in (hs i) (hs j) (hs k) (hs l)
  have he (x : X) (hx : x ∈ B y ∩ thin q B) :=
    (sym_mem a.e.sym).mp (mem_inter.mp hx).1
  have h₁ := a.gap_est hij (he _ hi) (he _ hj)
  have h₂ := a.gap_est hik (he _ hi) (he _ hk)
  have h₃ := a.gap_est hjk (he _ hj) (he _ hk)
  have := a.gap_est hil (he _ hi) (he _ hl)
  have := a.gap_est hjl (he _ hj) (he _ hl)
  have := a.gap_est hkl (he _ hk) (he _ hl)
  have := a.gap_pos (mem_inter.mp hl).2
  have := a.small l
  have := a.gap_pos (mem_inter.mp hi).2
  have := a.gap_pos (mem_inter.mp hj).2
  have := a.gap_pos (mem_inter.mp hk).2
  have := a.small i
  have := a.small j
  have := a.small k
  have := a.e.thin_bd
  have := a.w.base
  omega

lemma cp_nine (i : X) : cp q B i ≤ 9 := by
  have hi (x : X) : posW q B x ≤ 3 := max_le (a.three_def x) (by decide)
  have := cp_cap a.e.sym hi i
  have := a.few_incident i
  omega

lemma short_common {i j : X} (hne : i ≠ j) (h : B i ∩ B j ≠ ∅) :
    #(gaps q B i ∩ gaps q B j) ≤ 28 := by
  obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp h
  have := a.gap_est hne (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have := a.cp_nine i
  have := a.cp_nine j
  omega

lemma gap_hi (i : X) : (#(gaps q B i) : ℤ) ≤ q*f q B i + 10 := by
  have := a.e.miss_hi i
  have := a.cp_nine i
  have := card_le_card (show gaps q B i ⊆ miss B i from inter_subset_left)
  omega

lemma many_paths {i p : X} (hn : p ∉ B i) : q - 10^16 - 3 ≤ HMY.paths B i p := by
  have ht : (#(miss B i ∩ B p) : ℤ) ≤ (#(fullMiss q B i) : ℤ) + #(B p ∩ thin q B) := by
    apply cover_card
    intro x hx
    obtain ⟨hi,hp⟩ := mem_inter.mp hx
    have := a.lo x
    simp only [fullMiss,mem_filter,mem_inter,mem_thin,hi,hp,true_and]
    omega
  have := a.few_missed i
  have := a.three_def p
  have := deg_f q B p
  rw [← sym_J a.e.sym] at ht
  have := a.few_incident p
  rw [paths_eq a.e.free hn,a.e.sym,sym_r a.e.sym]
  omega
end Tight


end
end HMY
