module

public import HMY.TraceGap
public import HMY.SquareCount
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {Q : Board X X} {S T : Finset X}

lemma pairs_mono {a b : ℤ} (ha : 0 ≤ a) (h : a ≤ b) : pairs a ≤ pairs b := by
  by_cases hu : a=0
  · rw [hu,show pairs 0 = 0 from rfl]
    exact pairs_nn _
  unfold pairs
  nlinarith [mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a-1 by omega)]

lemma touch_le (e : Enlarge A B) (h : S ⊆ T) (x : X) : touch A S x ≤ touch B T x :=
  Int.ofNat_le.mpr (card_le_card (inter_subset_inter (e x) h))

lemma toll_le (h : ∀ x, touch A S x ≤ touch B T x) : toll A S ≤ toll B T :=
  sum_le_sum fun i _ => pairs_mono (touch_nn _ _ _) (h i)

lemma toll_mono (en : Enlarge A B) (h : S ⊆ T) : toll A S ≤ toll B T :=
  toll_le (touch_le en h)

lemma toll_floor (A : Board X X) (T : Finset X) (i : X) :
    pairs (touch A T i) ≤ toll A T :=
  single_le_sum (f:=fun x => pairs (touch A T x)) (fun _ _ => pairs_nn _) (mem_univ _)

def incSum (A : Board X X) (S T : Finset X) := ∑ i ∈ S, touch A T i

lemma inc_swap (hs : dual A = A) (S T : Finset X) : incSum A S T = incSum A T S :=
  inter_swap A hs S T

lemma inc_two (g : Simple G) (S : Finset X) :
    ∃ m : ℤ, incSum G S S = 2*m := by
  unfold incSum touch
  simp_rw [inter_comm _ S]
  exact degree_even_on g.sym S (fun i _ => g.diag i)

/-- Ordered pairs of distinct points have either one witness or none. -/
lemma witness_count (hB : Free B) (hs : dual B = B) (T : Finset X) :
    toll B T = pairs (#T) - incSum (miss B) T T := by
  have he (x : X) (hx : x ∈ T) :
      load B (fun i => touch B T i - 1) x = (#T:ℤ)-1-touch (miss B) T x := by
    have ht := sum_miss hB x T
    simp only [ite_eq_left hx,hs] at ht
    rw [load,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold touch
    linarith
  have h := sum_congr (s₁:=T) rfl he
  rw [load_sum,hs,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  unfold toll pairs incSum
  rw [← h]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma touch_loop (l : Looped G B) (i : X) :
    touch B T i = touch G T i + if i ∈ T ∩ loops B then 1 else 0 := by
  by_cases hi : i ∈ T ∩ loops B
  · have hh : B i ∩ T = insert i (G i ∩ T) := by
      ext x
      rw [mem_insert,mem_inter,mem_inter]
      obtain ⟨ht,hl⟩ := mem_inter.mp hi
      refine ⟨fun h => ?_,fun h => ?_⟩
      · by_cases hn : x=i
        · exact Or.inl hn
        exact Or.inr ⟨l.off h.1 hn,h.2⟩
      · rcases h with e|h
        · subst x; exact ⟨mem_loops.mp hl,ht⟩
        exact ⟨l.en _ h.1,h.2⟩
    rw [touch,touch,hh,card_insert_of_notMem (fun h => l.simple.diag _ (mem_inter.mp h).1),
      ite_eq_left hi,Nat.cast_add,Nat.cast_one]
  have hh : B i ∩ T = G i ∩ T := by
    apply Subset.antisymm _ (inter_subset_inter (l.en _) (Subset.refl _))
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨l.off h₁ ?_,h₂⟩
    intro e
    subst x
    exact hi (mem_inter.mpr ⟨h₂,mem_loops.mpr h₁⟩)
  rw [touch,touch,hh,ite_eq_right hi,add_zero]

lemma toll_off_diag (l : Looped G B) (T : Finset X) :
    toll B T = toll G T + 2*incSum G T (T ∩ loops B) := by
  have he (i : X) (_ : i ∈ univ) :
      pairs (touch B T i) = pairs (touch G T i) +
        2*(if i ∈ T ∩ loops B then touch G T i else 0) := by
    rw [touch_loop l]
    unfold pairs
    split <;> ring
  rw [toll,sum_congr rfl he,sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter,
    inc_swap l.simple.sym]
  rfl

lemma PlaneData.toll_full (p : PlaneData q G B) (T : Finset X) :
    toll B T = pairs (#T) := by
  rw [witness_count p.l.free p.l.sym,incSum]
  simp [touch,p.all_meet]

lemma PlaneData.toll_graph (p : PlaneData q G B) (T : Finset X) :
    toll G T = pairs (#T) - 2*incSum G T (T ∩ loops B) := by
  have := p.toll_full T
  rw [toll_off_diag p.l T] at this
  omega


end
end HMY
