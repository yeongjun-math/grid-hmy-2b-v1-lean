module

public import HMY.SquareCount

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

/-- The excess codegree, extended by zero on the diagonal. -/
def R (G : Board X X) (x y : X) : ℤ :=
  if x=y then 0 else max ((#(G x ∩ G y):ℤ)-1) 0

def errors (G : Board X X) (x : X) := ∑ y, R G x y
def burden (G : Board X X) (x y : X) := load G (R G y) x
def expense (G : Board X X) (x y : X) := ∑ z ∈ G y, burden G x z

@[simp] lemma refl_R (G : Board X X) (x : X) : R G x x = 0 := by simp [R]
lemma flip_R (G : Board X X) (x y : X) : R G x y = R G y x := by
  unfold R
  simp only [inter_comm (G y),eq_comm (a:=y) (b:=x)]
lemma R_nn (G : Board X X) (x y : X) : 0 ≤ R G x y := by
  unfold R; split <;> omega
lemma er_nn (G : Board X X) (x : X) : 0 ≤ errors G x :=
  sum_nonneg fun _ _ => R_nn _ _ _
lemma pos_R {x y : X} : 0 < R G x y ↔ x ≠ y ∧ 2 ≤ #(G x ∩ G y) := by
  by_cases h : x=y <;> simp [R,h]; omega
lemma R_le {x y : X} (h : x ≠ y) : (#(G x ∩ G y):ℤ) ≤ R G x y + 1 := by
  rw [R,ite_eq_right h]; omega
lemma R_eq {x y : X} (h : 0 < R G x y) : (#(G x ∩ G y):ℤ) = R G x y + 1 := by
  obtain ⟨hne,hc⟩ := pos_R.mp h
  rw [R,ite_eq_right hne]; omega

lemma meet_signed (G : Board X X) (i j : X) :
    (#(G i ∩ G j):ℤ) = 1 + (if i=j then (#(G i):ℤ)-1 else 0) -
      (if j ∈ miss G i then (1:ℤ) else 0) + R G i j := by
  by_cases h : i=j
  · subst j; simp
  by_cases he : G i ∩ G j = ∅
  · simp [h,Ne.symm h,he,R]
  have ht := card_pos.mpr (ne_empty_iff_nonempty.mp he)
  simp only [R,h,mem_miss,he,and_false,ite_false]
  omega

lemma sum_signed (g : Plain G) (i : X) (U : Finset X) :
    ∑ x ∈ G i, (#(G x ∩ U):ℤ) =
      (#U:ℤ) + (if i ∈ U then (#(G i):ℤ)-1 else 0) - #(miss G i ∩ U)
       + ∑ j ∈ U, R G i j := by
  have hm := sum_meet G i U
  rw [g.sym] at hm
  rw [← hm]
  simp_rw [meet_signed G i,sum_add_distrib,sum_sub_distrib]
  rw [card_inter_sum,sum_add_distrib,sum_ite_eq]
  simp

lemma signed_degree (g : Plain G) (sz : (Fintype.card X:ℤ)=q^2+q+1+h) (i : X) :
    (#(miss G i):ℤ) = h + q*f q G i + c q G i + errors G i := by
  have hs := sum_signed g i univ
  simp only [inter_univ,mem_univ,ite_true,card_univ,sz] at hs
  unfold c f errors
  rw [g.sym,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linear_combination hs

lemma walk_signed (g : Plain G) (q : ℤ) (v x : X) :
    (#(miss G v ∩ G x):ℤ) =
      (if x ∈ G v then 0 else f q G v - f q G x) + #(miss G x ∩ G v) +
        burden G x v - burden G v x := by
  have h₁ := sum_signed g v (G x)
  have h₂ := sum_meet G x (G v)
  rw [g.sym] at h₂
  have h₃ := sum_signed g x (G v)
  have h₄ : ∑ y ∈ G v, (#(G x ∩ G y):ℤ) =
      ∑ y ∈ G v, (#(G y ∩ G x):ℤ) := sum_congr rfl fun y _ => by rw [inter_comm]
  rw [h₄,h₁,h₃] at h₂
  simp only [sym_mem g.sym (i:=v) (j:=x)] at h₂
  unfold f burden load
  by_cases h : x ∈ G v <;> simp only [h,ite_true,ite_false] at h₂ ⊢ <;> omega

lemma via_count (g : Plain G) (v : X) (T : Finset X) :
    ∑ x ∈ T, (#(miss G v ∩ G x):ℤ) =
      ∑ y ∈ miss G v, (#(G y ∩ T):ℤ) := by
  simp_rw [inter_comm (miss G v),card_inter_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [sym_mem g.sym (i:=y)]


lemma R_fiber (g : Plain G) (v w : X) :
    (#((squares G).filter (fun z => z.1=v ∧ z.2.2.1=w)):ℤ) =
      (R G v w)^2 + R G v w := by
  rw [fiber_card g,touch]
  by_cases h : v = w
  · subst w
    simp [pairs]
  have he : mute G v w ∩ G v = G v ∩ G w := by
    ext x
    simp only [mem_inter,mem_mute]
    exact ⟨fun hh => ⟨hh.2,hh.1.1⟩,fun hh => ⟨⟨hh.2,Ne.symm h,g.ne hh.1⟩,hh.1⟩⟩
  rw [he,R,ite_eq_right h,pairs]
  by_cases hp : 0 < (#(G v ∩ G w):ℤ)
  · rw [max_eq_left (by omega : 0 ≤ (#(G v ∩ G w):ℤ)-1)]
    ring
  · rw [show (#(G v ∩ G w):ℤ)=0 by omega]
    norm_num

lemma R_total (g : Plain G) :
    (#(squares G):ℤ) = (∑ v, ∑ w, (R G v w)^2) + ∑ v, errors G v := by
  have hh := card_eq_sum_card_fiberwise (s:=squares G) (t:=univ)
    (f:=fun z => (z.1,z.2.2.1)) (by intro x _; simp)
  rw [hh,Nat.cast_sum,Fintype.sum_prod_type]
  simp_rw [Prod.mk.injEq,R_fiber g,sum_add_distrib,errors]

lemma R_sq (g : Plain G) : ∑ v, ∑ w, (R G v w)^2 ≤ (#(squares G):ℤ) := by
  rw [R_total g]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => er_nn _ _)
lemma er_sum (g : Plain G) : ∑ v, errors G v ≤ (#(squares G):ℤ) := by
  rw [R_total g]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma signed_energy (g : Plain G) (sz : (Fintype.card X:ℤ) = q^2+q+1+h) :
    (∑ i, (f q G i)^2) + (∑ i, (#(miss G i):ℤ)) + (∑ i, ∑ j, (R G i j)^2) =
      h * (Fintype.card X:ℤ) + (2*q+1)*deficit q G + #(squares G) := by
  simp_rw [signed_degree g sz]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,← mul_sum,sum_c g.sym,← deficit,R_total g]
  ring


end Removal

end
end HMY
