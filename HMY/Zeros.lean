module

public import HMY.Lower

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def markZero (B : Board X X) (i : X) : ℚ := if i ∈ unseen B then 1 else 0

namespace Turn
variable (s : Turn (miss B))
open Matrix

lemma zero_local (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : TwoSides q) (e : X × Bool) (j : ℕ) :
    markZero B (s.atN e (j+1)) ≤
      adj B (s.atN e 1) (s.atN e (2*j+2)) + adj B (s.atN e 0) (s.atN e (2*j+1)) := by
  unfold markZero
  split
  next he =>
    have h := s.local_transition hB hs hr hq e j
    rw [mem_unseen.mp he,Nat.cast_zero] at h
    linarith
  next =>
    rcases adj_binary B (s.atN e 1) (s.atN e (2*j+2)) with h|h <;>
      rcases adj_binary B (s.atN e 0) (s.atN e (2*j+1)) with h'|h' <;> linarith

lemma zero_trace (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : TwoSides q) (j : ℕ) :
    (#(unseen B) : ℚ) ≤ (s.lag (2*j+1)*adj B).trace := by
  have h := sum_le_sum (s:=univ) (fun e _ => s.zero_local hB hs hr hq e j)
  rw [sum_add_distrib,s.sum_lag hs] at h
  have h₁ := Equiv.sum_comp (s.T^(j+1)) (fun e => markZero B e.1)
  have h₂ := Equiv.sum_comp s.T (fun e => adj B (s.atN e 0) (s.atN e (2*j+1)))
  simp only [next_at] at h₂
  rw [s.sum_lag hs] at h₂
  rw [h₂] at h
  have hm : ∑ e : X × Bool, markZero B (s.atN e (j+1)) = 2*(#(unseen B):ℚ) := by
    unfold atN
    rw [h₁,Fintype.sum_prod_type]
    have hc : ∑ x, markZero B x = (#(unseen B) : ℚ) := by
      simp only [markZero,sum_boole,filter_mem_eq_inter,univ_inter]
    simp only [Fintype.sum_bool,sum_add_distrib,hc,two_mul]
  rw [hm] at h
  linarith

include s in
lemma zero_bound [Nonempty X] (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : TwoSides q) (hd : Regular 1 (miss B)) :
    (#(unseen B) : ℤ) ≤ 2*(q+1) ∧
      ((#(unseen B) : ℤ) = 2*(q+1) → (#(unseen B):ℚ) = (adj (miss B) * adj B).trace) := by
  have hp : (0:ℚ) < orderOf s.T := by exact_mod_cast s.period.1
  have ht := s.odd_trace hq hd hr (regular_commute hB hs hr) (regular_square hB hs hr)
  rw [oddSum,Matrix.sum_mul,trace_sum] at ht
  have hh (j : ℕ) (_ : j ∈ range (orderOf s.T)) := s.zero_trace hB hs hr hq j
  constructor
  · have he := sum_le_sum hh
    rw [ht,sum_const,card_range,nsmul_eq_mul] at he
    have hu : (#(unseen B):ℚ) ≤ 2*((q:ℚ)+1) := by
      apply le_of_mul_le_mul_left _ hp
      linarith
    exact_mod_cast hu
  · intro he
    have hq' : (#(unseen B):ℚ) = 2*((q:ℚ)+1) := by exact_mod_cast he
    have hz := (sum_eq_sum_iff_of_le hh).mp (by
      rw [ht,sum_const,card_range,nsmul_eq_mul,hq']
      ring) 0 (mem_range.mpr s.period.1)
    simpa only [Nat.mul_zero,Nat.zero_add,s.lag_one] using hz
end Turn

structure ResidualTwo (q : ℤ) (B : Board X X) : Prop where
  large : 8 ≤ q
  sides : TwoSides q
  size : (Fintype.card X : ℤ) = q^2+q+1+2
  free : Free B
  sym : dual B = B
  reg : Regular q B

namespace ResidualTwo
variable (a : ResidualTwo q B)
include a
lemma degree_two (i : X) : #(miss B i) = 2 := by
  have := regular_miss a.free a.reg a.size i
  omega

lemma zero_incident {i : X} (hi : i ∈ unseen B) : ∃ j ∈ miss B i, j ∈ B i := by
  obtain ⟨u,v,hn,he⟩ := card_eq_two.mp (a.degree_two i)
  have ht := nonloop_change a.free a.sym a.reg a.sides.even he hn (mem_unseen.mp hi)
  simp only [adj_apply] at ht
  rw [he]
  rcases ht with ⟨h,_⟩|⟨_,h⟩
  · exact ⟨u,mem_insert_self _ _,by by_contra hh; simp [hh] at h⟩
  · exact ⟨v,mem_insert_of_mem (mem_singleton_self _),by by_contra hh; simp [hh] at h⟩

lemma zero_cap : (#(unseen B) : ℤ) ≤ 2*(q+1) ∧
    ((#(unseen B) : ℤ) = 2*(q+1) → ∀ i j, j ∈ miss B i → j ∈ B i → i ∈ unseen B) := by
  have hc := a.degree_two
  have hd : Regular 1 (miss B) := by simp [Regular,f,miss_symmetric,hc]
  obtain ⟨s⟩ := turn_exists (miss_symmetric B) hc
  have : Nonempty X := Fintype.card_pos_iff.mp (by have := a.size; have := a.large; nlinarith)
  obtain ⟨he,ht⟩ := s.zero_bound a.free a.sym a.reg a.sides hd
  refine ⟨he,?_⟩
  intro hz
  have hu (i : X) (_ : i ∈ univ) :
      markZero B i ≤ (adj (miss B) * adj B) i i := by
    rw [adj_left]
    simp only [adj_apply,← mem_dual (B := B) (i := _) (p := i),a.sym,sum_boole]
    unfold markZero
    split
    next hi =>
      obtain ⟨j,hj,h⟩ := a.zero_incident hi
      have hv := card_pos.mpr (show ((miss B i).filter (fun x => x ∈ B i)).Nonempty from
        ⟨j,mem_filter.mpr ⟨hj,h⟩⟩)
      exact_mod_cast hv
    next => positivity
  have hv : ∑ i, markZero B i = (adj (miss B) * adj B).trace := by
    rw [← ht hz]
    simp only [markZero,sum_boole,filter_mem_eq_inter,univ_inter]
  intro i j hj h
  have ha := (sum_eq_sum_iff_of_le hu).mp hv i (mem_univ i)
  by_contra hn
  rw [markZero,ite_eq_right hn,adj_left] at ha
  simp only [adj_apply,← mem_dual (B := B) (i := _) (p := i),a.sym,sum_boole] at ha
  have hh := card_pos.mpr (show ((miss B i).filter (fun x => x ∈ B i)).Nonempty from
    ⟨j,mem_filter.mpr ⟨hj,h⟩⟩)
  exact (ne_of_gt (show (0:ℚ) < #((miss B i).filter (fun x => x ∈ B i)) by exact_mod_cast hh)) ha.symm
end ResidualTwo


end
end HMY
