module

public import HMY.LiftDuo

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

def box (C : Board X X) (D : Wt X) (i : X) := ∑ a ∈ C i, ∑ b ∈ C i, D a b
def mixed (C : Board X X) : Wt X := fun i j => left C (R C) i j * left C (U C) i j
def plus (D : Wt X) : Wt X := fun i j => max (D i j) 0
def positive (C : Board X X) : Wt X := plus (rot C (R C))

namespace Uniform
variable (p : Uniform q C)
include p

lemma subload (w : X → ℤ) (S : Finset X) (x : X) :
    ∑ i ∈ C x ∩ S, w i = load C (fun i => ind S i * w i) x :=
  (inc_sum _ _ _).symm

lemma count_inter (f : X → ℤ) (D : Wt X) :
    ∑ x, f x * box C D x = ∑ a, ∑ b, D a b * ∑ x ∈ C a ∩ C b, f x := by
  have he (x : X) : f x * box C D x =
      ∑ a, (load C (D a) x) * (ind (C a) x * f x) := by
    simp_rw [mul_comm (load C _ x),mul_assoc,← mul_assoc (ind _ x)]
    have h (a : X) : ind (C a) x = ind (C x) a := by
      simp only [ind,p.adj (i:=x) (j:=a)]
    simp_rw [h,mul_assoc]
    rw [inc_sum,univ_inter,← mul_sum]
    rfl
  rw [sum_congr rfl (fun x _ => he x),sum_comm]
  apply sum_congr rfl
  intro a _
  have hh := load_swap C (D a) (fun x => ind (C a) x * f x)
  rw [p.sym] at hh
  simp_rw [mul_comm (load C (D a) _)]
  rw [hh]
  exact sum_congr rfl fun b _ => by rw [← p.subload,inter_comm]

lemma off_square (w : X → ℤ) (S : Finset X) :
    ∑ x ∈ S, (load C w x)^2 =
      ∑ a, ∑ b, w a * w b * (#((C a ∩ C b) ∩ S):ℤ) := by
  have h := p.count_inter (ind S) (fun a b => w a*w b)
  have ha (x : X) : box C (fun a b => w a*w b) x = (load C w x)^2 := by
    unfold box load
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [ha,inc_sum,univ_inter] at h
  simp_rw [ind,← card_inter_sum] at h
  simp_rw [inter_comm S] at h
  exact h

lemma W_box (i : X) : box C (R C) i = ∑ j, (W C i j)^2 := by
  have hu (x : X) (hx : x ∈ C i) (y : X) (hy : y ∈ C i) :
      R C x y = W C x y := by
    have ht := not_missed (p.swap hx) (p.swap hy)
    simp [U,ht]
  have he (x : X) (hx : x ∈ C i) : ∑ y ∈ C i, R C x y = left C (W C) x i := by
    have hh := p.comm i x
    rw [rot] at hh
    rw [← sub_eq_zero.mp hh,left_sym (W_sym C)]
    exact sum_congr rfl (hu x hx)
  rw [box,sum_congr rfl he]
  change left C (left C (W C)) i i = _
  have hn : ∑ t, W C t i = 0 := by
    simp_rw [W_sym C _ i]
    exact p.sum_W _
  rw [p.square_left,hn,W_diag,mul_zero,add_zero,zero_add]
  exact sum_congr rfl fun t _ => by rw [W_sym C t i,sq]

lemma mixed_box (x : X) :
    box C (mul (R C) (U C)) x = ∑ y, mixed C x y := by
  unfold box mul mixed left
  have ht (a : X) :
      ∑ b ∈ C x, ∑ y, R C a y * U C y b =
      ∑ y, R C a y * ∑ b ∈ C x, U C b y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp_rw [U_sym C y _,mul_sum]
  simp_rw [ht]
  rw [sum_comm]
  simp_rw [sum_mul]

end Uniform

end Lift

end
end HMY
