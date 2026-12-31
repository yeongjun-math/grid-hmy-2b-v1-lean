module

public import HMY.RootModel
public import HMY.Blocks
public import HMY.Return
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

/-- A uniform structural alternative for a deficit up to 3q. -/
theorem wider_structure (g : Simple G) (ex : Exchange G) (w : Large q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1+h) (lo : -2 ≤ h) (hi : h ≤ 0)
    (tot : deficit q G ≤ 3*q) (dm : ∀ i, q < 10*(#(G i):ℤ)) :
    (∃ i j S T, SplitSets q G i j S T) ∨
    ∃ B I, Tight q h G B ∧ Roots q B I := by
  have hq := w.base
  have e := initial_bounds g.free g.sym (by omega) lo (by omega) sz tot dm
  have s := sparse_diagonal e w g ex
  rcases s.dichotomy with he|hp
  · exact Or.inl he
  obtain ⟨B,hB⟩ := s.tighten hp
  obtain ⟨I,d⟩ := roots_exist q B
  exact Or.inr ⟨B,I,hB,d⟩

lemma def_identity (G : Board X X) (sz : (Fintype.card X:ℤ) = q^2+q+1+h) :
    deficit q G = target q + (h+1)*(q+1) - marks G := by
  rw [deficit_eq,sz]
  unfold target
  ring

lemma order_minus_three (g : Simple G) (hq : 100 ≤ q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1-3) :
    10*(target q-marks G) ≥ 33*q := by
  have ht := f_square g.free g.sym (h := -3) (q := q) (by omega)
  have h1 : deficit q G ≤ ∑ i, (f q G i)^2 := sum_le_sum fun _ _ => int_square _
  have hd := def_identity G (h := -3) (q := q) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < q by omega)
  nlinarith

lemma merged_count {i j : X} {S T : Finset X} (g : Simple G) (t : SplitSets q G i j S T)
    (hq : 0 ≤ q) : 1000*(marks G - marks (away (merge G i j S T) j)) ≤ q := by
  rw [away_count,mute_id (t.simple g) (t.isolated g)]
  exact t.near_marks g hq

lemma Roots.minus_two {I : Finset X} (d : Roots q B I) (a : Tight q (-2) G B) :
    5*(target q - marks G) ≥ 14*q := by
  have hq := a.w.base
  have he : 2 ≤ (#I:ℤ) := by have := (d.complete a (by decide)).1; omega
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ q-10^17 by omega)
  have ht := d.budget a
  have := def_identity G a.e.size
  omega

/-- An auxiliary upper bound two labels below the plane. -/
theorem order_minus_two (g : Simple G) (w : Large q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1-2) :
    5*(target q - marks G) ≥ 14*q := by
  obtain ⟨A,a,ex,hm⟩ := marks_best G g
  have hq := w.base
  by_contra! hn
  have dm (i : X) : q < 10*(#(A i):ℤ) := by
    have he := order_minus_three (a.away_graph i) (q := q) (by omega) (by
      rw [card_other,sz]; omega)
    rw [away_count,mute_count a] at he
    omega
  have he : (Fintype.card X:ℤ) = q^2+q+1+(-2) := by omega
  have := def_identity A he
  rcases wider_structure a ex w he (by decide) (by decide) (by omega) dm with
    ⟨i,j,S,T,t⟩|⟨B,I,hb,d⟩
  · have ht := order_minus_three ((t.simple a).away_graph j) (q := q) (by omega)
      (by rw [card_other,sz]; omega)
    have := merged_count a t (by omega)
    omega
  · have := d.minus_two hb
    omega

lemma Roots.rank_one {I : Finset X} (d : Roots q B I) (a : Tight q (-1) G B)
    (r : Arith q) (hm : 5*(target q - marks G) ≤ 12*q) : #I = 1 := by
  obtain ⟨hl,C,hf,hs,hr,_⟩ := d.complete a (by decide)
  have hq := a.w.base
  have ht := d.budget a
  have := def_identity G a.e.size
  have hu : (#I:ℤ) < 3 := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh (show 0 ≤ q-10^17 by omega)
    omega
  by_contra hn
  have he : (Fintype.card (X ⊕ I):ℤ) = q^2+q+1+1 := by
    rw [Fintype.card_sum,Fintype.card_coe,Nat.cast_add,a.e.size]
    omega
  exact r.no_extra he C hf hs hr

lemma Roots.rank_zero {I : Finset X} (d : Roots q B I) (a : Tight q 0 G B)
    (r : Arith q) (hm : target q - 2*q + 6 ≤ marks G) : Polar q G := by
  obtain ⟨_,C,hf,hs,hr,he⟩ := d.complete a (by decide)
  have hq := a.w.base
  have sz : (Fintype.card X:ℤ) = q^2+q+1 := by simpa using a.e.size
  have hsz : (Fintype.card (X ⊕ I):ℤ) = q^2+q+1+(#I:ℤ) := by
    rw [Fintype.card_sum,Fintype.card_coe,Nat.cast_add,sz]
  have hv := model_edges a.l.simple sz hf hs hr he (by rw [Fintype.card_coe]; exact d.rank a)
  rw [Fintype.card_coe] at hv
  have h0 : #I = 0 := by
    by_cases hg : 3 ≤ (#I:ℤ)
    · have := mul_le_mul_of_nonneg_right hg (show 0 ≤ q-1 by omega)
      exfalso
      linarith [Int.natCast_nonneg (#(loops (oldBlock C)))]
    by_cases h1 : #I = 2
    · have hb := strong_trace r.sides (by omega) (by omega) C hf hs hr
      have ht := loop_cut C
      rw [Fintype.card_coe] at ht
      rw [h1] at ht hv
      norm_num at hv ht
      omega
    by_contra hn
    exact r.no_extra (by omega) C hf hs hr
  have hI : I = ∅ := card_eq_zero.mp h0
  have hz (i : X) : f q B i = 0 := by
    have := a.lo i
    by_contra hn
    have h := d.cover (x := i) (mem_thin.mpr (by omega))
    simp [hI] at h
  exact ⟨sz,B,a.l,hz,by rwa [a.e.sym]⟩

end
end HMY
