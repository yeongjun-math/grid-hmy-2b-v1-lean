module

public import HMY.DenseMass

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal


/-- Delete a family of ordered pairs and their reverses. -/
def cull (G D : Board X X) : Board X X :=
  fun i => (G i).filter fun j => j ∉ D i ∧ i ∉ D j
@[simp] lemma in_cull {i j : X} : j ∈ cull G A i ↔ j ∈ G i ∧ j ∉ A i ∧ i ∉ A j := by
  simp only [cull,mem_filter]
lemma cull_sub (G D : Board X X) : Enlarge (cull G D) G := fun _ => filter_subset _ _
lemma cull_plain (g : Plain G) (D : Board X X) : Plain (cull G D) := by
  refine ⟨sym_of_mem ?_,fun x h => g.diag _ (cull_sub _ _ _ h)⟩
  intro x y h
  obtain ⟨a,b,c⟩ := in_cull.mp h
  exact in_cull.mpr ⟨g.flip a,c,b⟩

lemma cull_cost (G D : Board X X) : loss G (cull G D) ≤ 2*marks D := by
  have hs : loss G (cull G D) ≤ (#(sheet D):ℤ) + #(sheet (dual D)) := by
    apply cover_card
    rintro ⟨x,y⟩ h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    simp only [mem_sheet,mem_dual] at *
    rw [in_cull] at h2
    tauto
  rw [sheet_card,sheet_card,marks_dual] at hs
  omega

lemma cull_row (G D : Board X X) (i : X) (S : Finset X)
    (hs : D i ⊆ S) (ht : ∀ j, i ∈ D j → j ∈ S) :
    (#(G i):ℤ) ≤ #(cull G D i) + (#S:ℤ) := by
  apply cover_card
  intro j hj
  by_cases h : j ∈ S
  · exact Or.inr h
  exact Or.inl (in_cull.mpr ⟨hj,fun a => h (hs a),fun a => h (ht j a)⟩)

lemma loss_marks (en : Enlarge A G) : marks G - marks A = loss G A := by
  rw [marks_diff,loss_enlarge en,sub_zero]

lemma loss_row (en : Enlarge A G) (i : X) :
    (#(G i):ℤ) ≤ (#(A i):ℤ) + loss G A := by
  have he := single_le_sum (f:=fun j => (#(G j):ℤ) - #(A j))
    (fun j _ => sub_nonneg.mpr (Int.ofNat_le.mpr (card_le_card (en j)))) (mem_univ i)
  rw [sum_sub_distrib,← marks,← marks,loss_marks en] at he
  omega

lemma Dense.sub (b : Dense q h G) (g : Plain A) (e : Enlarge A G)
    (he : target q - 4*q ≤ marks A) : Dense q h A :=
  ⟨g,b.hq,b.lo,b.hi,b.sz,he,(Int.ofNat_le.mpr (card_le_card (square_sub e))).trans b.sqs⟩

def through (G : Board X X) (i j : X) : ℤ :=
  #((squares G).filter (fun z => z.1=i ∧ z.2.1=j))

lemma through_count (G : Board X X) :
    ∑ i, ∑ j, through G i j = (#(squares G):ℤ) := by
  have hh := card_eq_sum_card_fiberwise (s:=squares G) (t:=univ)
    (f:=fun z => (z.1,z.2.1)) (by intro x _; simp)
  rw [hh,Nat.cast_sum,Fintype.sum_prod_type]
  simp only [through,Prod.mk.injEq]

lemma through_mono (e : Enlarge A G) (i j : X) : through A i j ≤ through G i j :=
  Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ (square_sub e)))

def Light (q : ℤ) (G : Board X X) : Prop := ∀ i j, 10^14 * through G i j ≤ q

lemma Light.sub (a : Light q G) (e : Enlarge A G) : Light q A := by
  intro i j
  have := through_mono e i j
  have := a i j
  omega

lemma lighten (g : Plain G) (q : ℤ) (hq : 0 ≤ q) :
    ∃ A, Plain A ∧ Enlarge A G ∧ Light q A ∧ q*loss G A ≤ 2*10^14*#(squares G) := by
  let D : Board X X := fun i => univ.filter fun j => q < 10^14 * through G i j
  refine ⟨cull G D,cull_plain g D,cull_sub _ _,?_,?_⟩
  · intro i j
    by_cases h : j ∈ cull G D i
    · have hd := (in_cull.mp h).2.1
      simp only [D,mem_filter,mem_univ,true_and] at hd
      have := through_mono (cull_sub G D) i j
      omega
    · have he : (squares (cull G D)).filter (fun z => z.1=i ∧ z.2.1=j) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨x,y,u,v⟩ ht
        obtain ⟨ht,hx,hy⟩ := mem_filter.mp ht
        change x=i at hx
        change y=j at hy
        subst x y
        exact h (in_squares.mp ht).1
      simp [through,he,hq]
  · have he (i : X) (_ : i ∈ univ) : (#(D i):ℤ)*q ≤ ∑ j, 10^14 * through G i j := by
      apply cost_of_set (fun j => mul_nonneg (by norm_num) (Int.natCast_nonneg _))
      intro j hj
      exact le_of_lt (mem_filter.mp hj).2
    have hs := sum_le_sum he
    simp_rw [← sum_mul,← mul_sum,through_count] at hs
    change marks D * q ≤ _ at hs
    linarith only [hs,mul_le_mul_of_nonneg_left (cull_cost G D) hq]

def Gap (q : ℤ) (G : Board X X) : Prop :=
  ∀ i, G i ≠ ∅ → q ≤ 10^11 * (#(G i):ℤ)

lemma isolate (b : Dense q h G) (hq : 10^20 ≤ q) :
    ∃ A, Plain A ∧ Enlarge A G ∧ (∀ i, A i ≠ ∅ → 2*q ≤ 10^11*(#(A i):ℤ)) ∧
      10^7*loss G A ≤ q := by
  let S := univ.filter fun i => 10^10 * (#(G i):ℤ) < q
  let D : Board X X := fun i => if i ∈ S then G i else ∅
  have hn : (#S:ℤ) ≤ 144 := by
    have hs : (#S:ℤ)*q^2 ≤ ∑ i, 4*(f q G i)^2 := by
      apply cost_of_set (fun i => mul_nonneg (by norm_num) (sq_nonneg _))
      intro i hi
      have := (mem_filter.mp hi).2
      have hd : q ≤ 2*f q G i := by unfold f; omega
      nlinarith only [hd,show 0 ≤ q by omega]
    rw [← mul_sum] at hs
    apply le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
    linarith only [hs,b.fsq]
  refine ⟨cull G D,cull_plain b.toPlain D,cull_sub _ _,?_,?_⟩
  · intro i hi
    have hs : i ∉ S := by
      intro h
      apply hi
      ext j
      simp [D,h]
      tauto
    have hl := cull_row G D i S (by simp [D,hs])
      (fun j hj => by by_contra h; simp [D,h] at hj)
    simp only [S,mem_filter,mem_univ,true_and] at hs
    omega
  · have hs : 10^10*marks D ≤ (#S:ℤ)*q := by
      rw [marks,mul_sum]
      have hE (i : X) : 10^10*(#(D i):ℤ) = if i ∈ S then 10^10*(#(G i):ℤ) else 0 := by
        by_cases hi : i ∈ S <;> simp [D,hi]
      simp_rw [hE]
      rw [sum_ite_mem,univ_inter]
      exact isum_hi fun i hi => le_of_lt (mem_filter.mp hi).2
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ q by omega)
    have := cull_cost G D
    omega



def flag (S : Finset X) (i : X) : ℤ := if i ∈ S then 1 else 0
lemma flag_sum (S : Finset X) : ∑ i, flag S i = (#S:ℤ) := by simp [flag]
lemma flag_sq (S : Finset X) : (fun i => (flag S i)^2) = flag S := by
  funext i
  by_cases h : i ∈ S <;> simp [h,flag]

lemma toll_bound (g : Plain G) {z : ℤ} (hz : 0 ≤ z)
    (he : (#(squares G):ℤ) ≤ z^2) (S : Finset X) :
    toll G S ≤ (#S:ℤ)^2 + z*(#S:ℤ) := by
  have hn (i : X) : 0 ≤ flag S i := by unfold flag; split <;> norm_num
  have ht := norm_spread g hn hz he
  unfold spread at ht
  rw [flag_sq,flag_sum] at ht
  apply le_trans _ ht
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  have hm : load G (flag S) i = touch G S i := by
    rw [touch,inter_comm,card_inter_sum]; rfl
  rw [hm,pairs]
  ring

lemma internal_bound (g : Plain G) {z : ℤ} (hz : 0 ≤ z)
    (he : (#(squares G):ℤ) ≤ z^2) (S : Finset X) :
    (∑ i ∈ S, touch G S i)^2 ≤ (#S:ℤ)*(2*((#S:ℤ)^2+z*(#S:ℤ)) + #S) := by
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) (touch G S)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have hi (i : X) (_ : i ∈ S) : (touch G S i)^2 ≤ 2*pairs (touch G S i) + 1 := by
    unfold pairs
    linarith only [sq_nonneg (touch G S i - 1)]
  have hl := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hl
  have hb := (weight_total (fun i => pairs_nn (touch G S i)) S).trans (toll_bound g hz he S)
  linarith only [hl,hb]

def collision (G : Board X X) (S : Finset X) : Board X X := fun i =>
  if 2 ≤ touch G S i then G i ∩ S else ∅

lemma collision_cost (G : Board X X) (S : Finset X) : marks (collision G S) ≤ toll G S := by
  apply sum_le_sum
  intro i _
  unfold collision
  by_cases h : 2 ≤ touch G S i
  · rw [ite_eq_left h,← touch,pairs]
    nlinarith
  · rw [ite_eq_right h,card_empty,Nat.cast_zero]
    exact pairs_nn _

lemma collision_row (G : Board X X) (S : Finset X) (i : X) (hi : i ∉ S) :
    (#(G i):ℤ) ≤ #(cull G (collision G S) i) + (#S:ℤ) := by
  apply cull_row
  · unfold collision; split
    · exact inter_subset_right
    · exact empty_subset _
  · intro j hj
    unfold collision at hj
    split at hj
    · exact (hi (mem_inter.mp hj).2).elim
    · simp at hj

lemma collision_once (G : Board X X) (S : Finset X) (i : X) :
    #(cull G (collision G S) i ∩ S) ≤ 1 := by
  by_cases h : 2 ≤ touch G S i
  · have he : cull G (collision G S) i ∩ S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hx,hy⟩ := mem_inter.mp hj
      obtain ⟨hx,hd,_⟩ := in_cull.mp hx
      apply hd
      rw [collision,ite_eq_left h]
      exact mem_inter.mpr ⟨hx,hy⟩
    simp [he]
  · apply (card_le_card (inter_subset_inter (cull_sub G (collision G S) i) (Subset.refl S))).trans
    unfold touch at h
    omega


end Removal

end
end HMY
