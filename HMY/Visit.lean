module

public import HMY.WalkCost

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

def rectangle (G : Board X X) : Board (X × X) (X × X) := fun z =>
  G z.1 ×ˢ G z.2
def cost (G : Board X X) (z : X × X) := R G z.1 z.2
def visitors (G : Board X X) (M : Finset (X × X)) :=
  touch (rectangle G) M

lemma rect_plain (g : Plain G) : Plain (rectangle G) := by
  refine ⟨sym_of_mem ?_,?_⟩
  · intro i j h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_product.mpr ⟨g.flip ha,g.flip hb⟩
  · intro i h; exact g.diag _ (mem_product.mp h).1

lemma rect_load (G : Board X X) (z : X × X) :
    load (rectangle G) (cost G) z = expense G z.1 z.2 := by
  unfold load rectangle
  rw [sum_product,sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  exact flip_R G x y

lemma visit_sum (g : Plain G) (M : Finset (X × X)) :
    ∑ z ∈ M, expense G z.1 z.2 = ∑ y, cost G y * visitors G M y := by
  have hr (z : X × X) : expense G z.1 z.2 = load (rectangle G) (cost G) z := (rect_load G z).symm
  simp_rw [hr]
  rw [load_sum,(rect_plain g).sym]
  rfl

lemma toll_exact (g : Plain G) (S : Finset X) :
    toll G S = ∑ x ∈ S, ∑ y ∈ S,
      ((#(G x ∩ G y):ℤ) - if x=y then (#(G x):ℤ) else 0) := by
  have h1 : ∑ x ∈ S, ∑ y ∈ S, (#(G x ∩ G y):ℤ) =
      ∑ i, (touch G S i)^2 := by
    have ht (x : X) : ∑ y ∈ S, (#(G x ∩ G y):ℤ) = load G (touch G S) x := by
      rw [sum_meet,g.sym]
      rfl
    simp_rw [ht]
    rw [load_sum,g.sym]
    simp [touch,sq]
  have h2 : ∑ x ∈ S, (#(G x):ℤ) = ∑ y, touch G S y := by
    have ht := load_sum G (fun _ => (1:ℤ)) S
    simpa [load,g.sym,touch] using ht
  simp_rw [sum_sub_distrib]
  rw [h1]
  have h3 (x : X) (hx : x ∈ S) :
      (∑ y ∈ S, if x=y then (#(G x):ℤ) else 0) = (#(G x):ℤ) := by
    rw [sum_ite_eq,ite_eq_left hx]
  rw [sum_congr rfl h3,h2,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold pairs; ring

lemma weight_pull {M : Finset Y} {u : Y → X} (h : Set.InjOn u ↑M)
    {p : X → ℤ} (hp : ∀ i, 0 ≤ p i) :
    ∑ x ∈ M, p (u x) ≤ ∑ i, p i := by
  rw [← sum_image h]
  exact weight_total hp _

lemma R_pull (g : Plain G) {M : Finset Y} {u : Y → X} (h : Set.InjOn u ↑M) :
    ∑ x ∈ M, ∑ y ∈ M, (R G (u x) (u y))^2 ≤ (#(squares G):ℤ) := by
  apply le_trans _ (R_sq g)
  refine le_trans ?_ (weight_pull h (p:=fun i => ∑ j, (R G i j)^2)
    (fun i => sum_nonneg fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro x _
  exact weight_pull h (fun j => sq_nonneg (R G (u x) j))

lemma rect_meet (G : Board X X) (e f : X × X) :
    (#(rectangle G e ∩ rectangle G f):ℤ) =
      (#(G e.1 ∩ G f.1):ℤ) * (#(G e.2 ∩ G f.2):ℤ) := by
  have he : rectangle G e ∩ rectangle G f = (G e.1 ∩ G f.1) ×ˢ (G e.2 ∩ G f.2) := by
    ext; simp only [rectangle,mem_inter,mem_product]; tauto
  rw [he,card_product,Nat.cast_mul]

lemma rect_aux {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a ≤ c+1) (hd : b ≤ d+1) : a*b ≤ 2+c^2+d^2 := by
  have he := mul_le_mul hc hd hb (ha.trans hc)
  linarith only [he,sq_nonneg (c-d),sq_nonneg (c-1),sq_nonneg (d-1)]

lemma visit_toll (g : Plain G) {M : Finset (X × X)}
    (hl : Set.InjOn Prod.fst (↑M : Set (X × X))) (hr : Set.InjOn Prod.snd (↑M : Set (X × X))) :
    toll (rectangle G) M ≤ 2*(#M:ℤ)^2 + 2*#(squares G) := by
  rw [toll_exact (rect_plain g)]
  have he (e) (he : e ∈ M) (f) (hf : f ∈ M) :
      (#(rectangle G e ∩ rectangle G f):ℤ) - (if e=f then (#(rectangle G e):ℤ) else 0)
      ≤ 2 + (R G e.1 f.1)^2 + (R G e.2 f.2)^2 := by
    by_cases hh : e=f
    · subst f; simp
    rw [ite_eq_right hh,sub_zero,rect_meet]
    exact rect_aux (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (R_le (fun h => hh (hl he hf h))) (R_le (fun h => hh (hr he hf h)))
  have ht := sum_le_sum fun e he' => sum_le_sum (he e he')
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  linarith only [ht,R_pull g hl,R_pull g hr]

lemma visit_upper (g : Plain G) {M : Finset (X × X)}
    (hl : Set.InjOn Prod.fst (↑M : Set (X × X))) (hr : Set.InjOn Prod.snd (↑M : Set (X × X))) :
    ∑ z ∈ M, expense G z.1 z.2 ≤ 2*(#M:ℤ)^2 + 3*#(squares G) := by
  have he (z : X × X) (_ : z ∈ univ) : cost G z * visitors G M z ≤
      (cost G z)^2 + cost G z + pairs (visitors G M z) := by
    have h1 : 0 ≤ cost G z := R_nn _ _ _
    have h2 : 0 ≤ visitors G M z := touch_nn _ _ _
    have h3 := pairs_nn (visitors G M z)
    by_cases h : 1 ≤ visitors G M z
    · unfold pairs at *
      linarith only [h,h3,sq_nonneg (cost G z - (visitors G M z - 1)),sq_nonneg (cost G z)]
    · rw [show visitors G M z = 0 by omega]
      simp [pairs]
      positivity
  have hu := sum_le_sum he
  rw [sum_add_distrib] at hu
  have he' : ∑ z, ((cost G z)^2 + cost G z) = (#(squares G):ℤ) := by
    rw [Fintype.sum_prod_type,R_total g]
    simp_rw [cost,errors,sum_add_distrib]
  rw [he'] at hu
  rw [visit_sum g]
  apply hu.trans
  change (#(squares G):ℤ) + toll (rectangle G) M ≤ _
  linarith only [visit_toll g hl hr]


end Removal

end
end HMY
