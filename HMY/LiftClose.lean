module

public import HMY.LiftEnergy

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Lift
open Removal
open Twin (Wt)
variable {C : Board X X} {s i j k l m u v w x y z a b : X}
variable {D E F H M B P V W₀ : Wt X} {T S L J : Finset X}
variable {e : ℤ}

def off (D : Wt X) := univ.filter fun i => row D i ≠ 2
def loud (D : Wt X) := univ.filter fun i => 0 < size D i
def nz (D : Wt X) (i : X) := univ.filter fun j => D i j ≠ 0
def long (q : ℤ) (D : Wt X) := univ.filter fun i => q < 10*size D i
def busy (q : ℤ) (C : Board X X) (T : Finset X) :=
  univ.filter fun i => q < 10*(#(C i ∩ T):ℤ)
def obstacle (C : Board X X) (D : Wt X) (i : X) :=
  univ.filter fun j => mul (W C) D i j ≠ mul D (W C) i j
def touching (C : Board X X) (i : X) (S : Finset X) :=
  S.biUnion fun j => if i=j then ∅ else C i ∩ C j

def shield (q : ℤ) (C : Board X X) (D : Wt X) :=
  off D ∪ (long q (rot C D) ∪ busy q C (loud (rot C D)))

def alone (C : Board X X) (S : Finset X) (i : X) :=
  C i \ (S ∪ touching C i S)

structure Close (q : ℤ) (C : Board X X) (D : Wt X) : Prop where
  sym : Sym D
  bound : ∀ i, size D i ≤ 4
  few : 10000*(#(off D):ℤ) ≤ q
  small : 10^12 * vol (rot C D) ≤ q^2

lemma not_off (h : i ∉ off D) : row D i = 2 := by
  by_contra e
  exact h (mem_filter.mpr ⟨mem_univ _,e⟩)

lemma not_loud (h : i ∉ loud D) (j : X) : D i j = 0 := by
  have ht : ¬0 < size D i := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  have := size_here D i j
  rw [abs_eq_max_neg] at this
  omega

lemma not_touch (hn : x ∉ touching C i S) (hx : x ∈ C i) (hj : j ∈ S) (he : j ≠ i) :
    x ∉ C j := by
  intro h
  apply hn
  apply mem_biUnion.mpr
  refine ⟨j,hj,?_⟩
  rw [ite_eq_right he.symm]
  exact mem_inter.mpr ⟨hx,h⟩

lemma nz_card (D : Wt X) (i : X) : (#(nz D i):ℤ) ≤ size D i := by
  have h := cost_of_set (s := nz D i) (a := 1)
    (fun j => abs_nonneg (D i j))
    (fun j hj => by have := (mem_filter.mp hj).2; rw [abs_eq_max_neg]; omega)
  simpa [size] using h

lemma loud_card (D : Wt X) : (#(loud D):ℤ) ≤ vol D := by
  have h := cost_of_set (s := loud D) (a := 1) (size_lo D)
    (fun i hi => by have := (mem_filter.mp hi).2; omega)
  simpa [vol] using h

namespace Tight
variable (p : Tight q C)
include p

lemma many_hits (ht : 1000000*(#T:ℤ) ≤ q^2) : 1000*(#(busy q C T):ℤ) ≤ q := by
  let S := busy q C T
  have h : (#S:ℤ)*q ≤ 10 * ∑ i ∈ S, (#(C i ∩ T):ℤ) := by
    rw [mul_sum]
    exact isum_lo (fun i hi => le_of_lt (mem_filter.mp hi).2)
  change 1000*(#S:ℤ) ≤ q
  by_contra! hn
  have hq := p.pos
  have hs : 0 < (#S:ℤ) := by omega
  have hh : q+8 ≤ 2000*(#S:ℤ) := by omega
  have hc : (#S:ℤ)^2+(q+8)*(#S:ℤ) ≤ 2001*(#S:ℤ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hh hs.le]
  have he := (p.between S T).trans (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg _))
  have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (#S:ℤ))
  have hm := (sq_le_sq₀ (mul_nonneg hs.le hq.le) (by positivity)).mpr h
  have hp : 0 < q^2*(#S:ℤ)^2 := by positivity
  linarith only [ht',hm,he,hp]

lemma obstacle_card (hd : ∀ i, size D i ≤ 4) (i : X) : #(obstacle C D i) ≤ 64 := by
  have h₁ := mul_size (p.W_bound i) hd
  have h₂ := mul_size (hd i) p.W_bound
  have h := cost_of_set (s := obstacle C D i) (a := 1)
    (w := fun j => |mul (W C) D i j| + |mul D (W C) i j|)
    (fun j => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by
      intro j hj
      have := (mem_filter.mp hj).2
      simp only [abs_eq_max_neg]
      omega)
  rw [sum_add_distrib] at h
  unfold size at h₁ h₂
  omega

lemma quiet (hd : Sym D) (h : row D i = row D j) (ht : j ∉ obstacle C D i) :
    rot C (rot C D) i j = 0 := by
  have hm : mul (W C) D i j = mul D (W C) i j := by
    by_contra he
    exact ht (mem_filter.mpr ⟨mem_univ _,he⟩)
  rw [p.rot_twice hd,h,hm]; ring

lemma touching (i : X) (T : Finset X) :
    (#(touching C i T):ℤ) ≤ (#T:ℤ)*5 := by
  apply Twin.union_bound
  intro j _
  split
  · simp
  · exact p.code (by assumption)

end Tight

end Lift

end
end HMY
