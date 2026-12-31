module

public import HMY.TracePair
public import HMY.LoopParity

@[expose] public section

namespace HMY
open Finset Matrix
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
set_option linter.unusedSectionVars false

variable {B : Board X X} {q : ℤ}

namespace Turn
variable (s : Turn (miss B))

/-- The commutator gives a conservation law for a first difference along odd chords.
    The conclusion also holds when the edge word is constant. -/
lemma chord_difference (hc : adj B * adj (miss B) = adj (miss B) * adj B)
    (e : X × Bool) (j : ℕ) :
    adj B (s.atN e 1) (s.atN e (2*j+2)) - adj B (s.atN e 0) (s.atN e (2*j+1)) =
    adj B (s.atN e (j+1)) (s.atN e (j+2)) - adj B (s.atN e j) (s.atN e (j+1)) := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    have hh := ih (s.T e)
    simp only [next_at] at hh
    have h : (adj B * adj (miss B)) (s.atN e 1) (s.atN e (2*j+2+1)) =
        (adj (miss B) * adj B) (s.atN e 1) (s.atN e (2*j+2+1)) := by rw [hc]
    obtain ⟨h₀,hn₀⟩ := s.neighbor_pair e 0
    obtain ⟨hj,hnj⟩ := s.neighbor_pair e (2*j+2)
    rw [adj_right,adj_left,miss_symmetric,hj,h₀,sum_insert (by simp [hnj]),
      sum_singleton,sum_insert (by simpa only [mem_singleton] using hn₀),sum_singleton] at h
    rw [Nat.mul_succ]
    linear_combination h + hh

lemma local_transition (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : TwoSides q) (e : X × Bool) (j : ℕ) :
    (1 : ℚ) ≤ (loopNbr B (s.atN e (j+1)):ℚ) +
      adj B (s.atN e 1) (s.atN e (2*j+2)) + adj B (s.atN e 0) (s.atN e (2*j+1)) := by
  have hc := s.chord_difference (regular_commute hB hs hr) e j
  have h₁ : 0 ≤ adj B (s.atN e 1) (s.atN e (2*j+2)) := by
    rcases adj_binary B (s.atN e 1) (s.atN e (2*j+2)) with h|h <;> linarith
  have h₂ : 0 ≤ adj B (s.atN e 0) (s.atN e (2*j+1)) := by
    rcases adj_binary B (s.atN e 0) (s.atN e (2*j+1)) with h|h <;> linarith
  by_cases h : loopNbr B (s.atN e (j+1)) = 0
  · obtain ⟨hd,hn⟩ := s.neighbor_pair e j
    rw [adj_sym hs (s.atN e j)] at hc
    rw [h,Nat.cast_zero]
    rcases nonloop_change hB hs hr hq.even hd hn h with ha|ha <;> linarith
  have hp : (1 : ℚ) ≤ loopNbr B (s.atN e (j+1)) := by
    exact_mod_cast (show 1 ≤ loopNbr B (s.atN e (j+1)) by omega)
  linarith

lemma sum_lag (hs : dual B = B) (j : ℕ) :
    ∑ e : X × Bool, adj B (s.atN e 0) (s.atN e j) = (s.lag j * adj B).trace := by
  rw [lag_trace]
  apply sum_congr rfl
  intro e _
  rw [at_zero]
  exact adj_sym hs _ _

lemma transition (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : TwoSides q) (j : ℕ) :
    (Fintype.card X:ℚ) ≤ ((q:ℚ)+1) * (#(loops B):ℚ) + (s.lag (2*j+1)*adj B).trace := by
  have h := sum_le_sum (s:=univ) (fun e _ => s.local_transition hB hs hr hq e j)
  rw [sum_add_distrib,sum_add_distrib,s.sum_lag hs] at h
  have h₁ := Equiv.sum_comp (s.T^(j+1)) (fun e => (loopNbr B e.1 : ℚ))
  have h₂ := Equiv.sum_comp s.T (fun e => adj B (s.atN e 0) (s.atN e (2*j+1)))
  simp only [next_at] at h₂
  rw [s.sum_lag hs] at h₂
  rw [h₂] at h
  have hm : ∑ e : X × Bool, (loopNbr B (s.atN e (j+1)) : ℚ) =
      2*(((q:ℚ)+1) * (#(loops B):ℚ)) := by
    rw [← nbr_total_q hr]
    unfold atN
    rw [h₁,Fintype.sum_prod_type]
    simp [sum_add_distrib,two_mul]
  rw [hm,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul] at h
  push_cast at h
  linarith

include s in
lemma transition_total [Nonempty X] (hB : Free B) (hs : dual B = B) (hr : Regular q B)
    (hq : TwoSides q) (hd : Regular 1 (miss B)) :
    (Fintype.card X:ℚ) ≤ ((q:ℚ)+1) * (#(loops B):ℚ) + 2*((q:ℚ)+1) := by
  have hp : (0:ℚ) < orderOf s.T := by exact_mod_cast s.period.1
  have ht := s.odd_trace hq hd hr (regular_commute hB hs hr) (regular_square hB hs hr)
  rw [oddSum,Matrix.sum_mul,trace_sum] at ht
  have h := sum_le_sum (s:=range (orderOf s.T)) fun j _ => s.transition hB hs hr hq j
  rw [sum_add_distrib,ht,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hp
  linarith

end Turn

/-- The main two-trace bound, valid independently of the asymptotic arguments. -/
theorem two_trace {q : ℤ} (hq : TwoSides q) (hp : 0 ≤ q)
    (sx : (Fintype.card X : ℤ) = q^2+q+1+2)
    (B : Board X X) (hB : Free B) (hs : dual B = B) (hr : Regular q B) :
    q-1 ≤ (#(loops B):ℤ) := by
  have hc (i : X) : #(miss B i) = 2 := by
    have := regular_miss hB hr sx i
    omega
  have hd : Regular 1 (miss B) := by simp [Regular,f,miss_symmetric,hc]
  obtain ⟨s⟩ := turn_exists (miss_symmetric B) hc
  have hq2 : 0 ≤ q^2 := sq_nonneg q
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have he : (Fintype.card X:ℤ) ≤ (q+1)*(#(loops B):ℤ) + 2*(q+1) := by
    exact_mod_cast (show (Fintype.card X:ℚ) ≤ (q+1:ℚ)*(#(loops B):ℚ) + 2*(q+1:ℚ)
        from Turn.transition_total s hB hs hr hq hd)
  by_contra! hn
  have hmul := mul_le_mul_of_nonneg_left (show (#(loops B):ℤ) ≤ q-2 by omega)
    (show 0 ≤ q+1 by omega)
  nlinarith

end
end HMY
