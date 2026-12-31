module

public import HMY.CandOffset

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Full
open Removal Lift
open Twin (Wt)
variable {C H Q : Board X X} {s i j k l m u v w x y z a b t : X}
variable {D E F M P V : Wt X} {T S L J B₀ : Finset X}
variable {d e r n b₀ a₀ c₀ : ℤ} {Z I K S₀ T₀ L₀ W₁ : Finset X}
set_option exponentiation.threshold 10000

lemma tile_join (hd : nn D) (h : T ⊆ L ∪ J) (S : Finset X) :
    tile D T S ≤ tile D L S + tile D J S := by
  have he := tile_mono hd h (Subset.refl S)
  have hh : tile D (L ∪ J) S + tile D (L ∩ J) S = tile D L S + tile D J S :=
    sum_union_inter
  linarith only [he,hh,tile_nn hd (L ∩ J) S]
lemma tile_join_right (hd : nn D) (hs : Sym D) (h : T ⊆ L ∪ J) (S : Finset X) :
    tile D S T ≤ tile D S L + tile D S J := by
  rw [tile_flip hs S T,tile_flip hs S L,tile_flip hs S J]
  exact tile_join hd h S

lemma tile_square_small {r n : ℤ} (hr : 0 < r) (hn : Root q n)
    (hb : 10^60*r ≤ q) {a : ℤ} (ha : a^2 ≤ 10^21*r*q^2) :
    10^10*a ≤ q*n := by
  have hq : 0 < q := by omega
  apply cs_root (by have := hn.pos; positivity)
  linarith only [ha,mul_le_mul_of_nonneg_right hb (sq_nonneg q),
    mul_le_mul_of_nonneg_left hn.low (sq_nonneg q),mul_pos hr (pow_pos hq 2)]

lemma small_parts (q : ℤ) (A : Board X X) (S : Finset X) :
    loose q A S ⊆ trimmed q A S ∧ club q A S ∩ coreSet q A S ⊆ trimmed q A S \ loose q A S :=
  ⟨subset_union_right,fun _ hi => mem_sdiff.mpr
    ⟨club_sub _ _ _ (mem_inter.mp hi).1,fun h => (loose_out h).1 (mem_inter.mp hi).1⟩⟩

lemma trim_diff (q : ℤ) (A : Board X X) (S : Finset X) :
    trimmed q A S \ loose q A S = club q A S ∪ coreSet q A S := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact (mem_union.mp ha).resolve_right hb
  intro hx
  exact mem_sdiff.mpr ⟨mem_union_left _ hx,fun he =>
    (mem_sdiff.mp (mem_filter.mp he).1).2 hx⟩

namespace Refined
variable (p : Refined q r d e b₀ A S)
include p

lemma edges_sparse (hn : Root q n) (ht : (#T:ℤ) ≤ 10^8*b₀) :
    10^10 * tile (line A) T (trimmed q A S) ≤ q*n := by
  apply tile_square_small p.bp hn p.bdeep
  unfold tile
  simp_rw [stripe_line,touch]
  apply (p.between T (trimmed q A S)).trans
  have he := (sq_le_sq₀ (Int.natCast_nonneg _) ((Int.natCast_nonneg _).trans p.new_size)).mpr
    p.new_size
  let J := trimmed q A S
  have hh : (#J:ℤ)^2 + 4*q*(#J:ℤ) ≤ 21*q^2 := by
    unfold J
    linarith only [he,mul_le_mul_of_nonneg_left p.new_size p.pos.le]
  have hq := p.pos
  linarith only [mul_le_mul ht hh (by positivity) (by have := p.bp; positivity),
    mul_pos p.bp (pow_pos p.pos 2)]

lemma reserve_sparse (hn : Root q n) :
    10^10*(∑ i ∈ loose q A S, reserve q A (trimmed q A S) i) ≤ q*n := by
  apply tile_square_small p.bp hn p.bdeep
  have ht := p.reserve_norm (trimmed q A S) (r:=10^6) (by norm_num)
    (by have := p.new_size; have := p.pos; omega)
  have h := (cs_on (loose q A S) (reserve q A (trimmed q A S))).trans
    (mul_le_mul p.small_loose ht (sum_nonneg fun _ _ => sq_nonneg _)
      (by have := p.bp; positivity))
  linarith only [h,mul_pos p.bp (pow_pos p.pos 2)]

lemma gap_small (i : X) : 10^5*gap q A i ≤ q := by
  have hh := (single_le_sum (f:=fun i => f q A i ^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans p.first_terms.2.1
  apply cs_root p.pos.le
  rw [mul_pow,gap,sq_abs]
  linarith only [hh,p.db,mul_le_mul_of_nonneg_right p.bdeep p.pos.le,mul_pos p.bp p.pos]

lemma reserve_point (i : X) :
    1000*(reserve q A (trimmed q A S) i + (#(club q A S ∩ coreSet q A S):ℤ)) ≤ 1001*q := by
  let C := club q A S
  let Z := coreSet q A S
  let T := trimmed q A S
  have hh : A i ∩ T ⊆ (A i ∩ Z) ∪ (C \ Z ∪ loose q A S) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    by_cases hz : x ∈ Z
    · exact mem_union_left _ (mem_inter.mpr ⟨ha,hz⟩)
    apply mem_union_right
    rcases mem_union.mp hb with hc|hc
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_union.mp hc).resolve_right hz,hz⟩)
    exact mem_union_right _ hc
  have ht := card_le_card hh
  have h₁ := card_union_le (A i ∩ Z) (C \ Z ∪ loose q A S)
  have h₂ := card_union_le (C \ Z) (loose q A S)
  have h₃ := card_sdiff_add_card_inter C Z
  have h₄ : (#C:ℤ) ≤ q+3*b₀ := p.club_size
  have h₅ : 10^5 * (#(A i ∩ Z):ℤ) ≤ q := p.roof.max i
  have h₆ := p.gap_small i
  have h₇ := p.bdeep
  have h₈ := p.small_loose
  change 1000*(reserve q A T i + (#(C ∩ Z):ℤ)) ≤ _
  rw [reserve_eq,touch]
  rw [gap,abs_eq_max_neg] at h₆
  omega

end Refined

end Full

end
end HMY
