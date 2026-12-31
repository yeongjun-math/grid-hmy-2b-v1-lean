module

public import HMY.RepeatedCover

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

variable {S : Finset X} {i j u v x y : X}

def alone (G : Board X X) (S : Finset X) (u : X) :=
  (G u).filter fun x => x ∉ S ∧ G x ∩ S ⊆ {u}
@[simp] lemma mem_alone : x ∈ alone G S u ↔ x ∈ G u ∧ x ∉ S ∧ G x ∩ S ⊆ {u} :=
  mem_filter

lemma alone_sub (G : Board X X) (S : Finset X) (u : X) :
    alone G S u ⊆ G u := filter_subset _ _

lemma pair_R {i j x y : X} (hi : i ≠ j) (he : x ≠ y)
    (h1 : x ∈ G i) (h2 : x ∈ G j) (h3 : y ∈ G i) (h4 : y ∈ G j) :
    0 < R G i j := by
  rw [pos_R]
  refine ⟨hi,?_⟩
  by_contra! h
  exact he (card_le_one.mp (by omega : #(G i ∩ G j) ≤ 1) _
    (mem_inter.mpr ⟨h1,h2⟩) _ (mem_inter.mpr ⟨h3,h4⟩))

lemma opposite (g : Plain G) (h : around G i j x y) : 0 < R G i x := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact pair_R e f a (g.flip b) (g.flip d) c

structure Good (q : ℤ) (G : Board X X) (S : Finset X) (u : X) : Prop where
  member : u ∈ S
  small : 10^14 * |f q G u| ≤ q
  local_mass : 10^14 * (∑ x ∈ alone G S u, posW q G x) ≤ q

namespace Screen
variable (a : Screen q h m w G S)
include a

lemma free_out (hij : i ≠ j) : #((G i ∩ G j) \ S) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxn⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hyn⟩ := mem_sdiff.mp hy
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨h3,h4⟩ := mem_inter.mp hy
  by_contra hne
  have hr := pair_R hne hij (a.toPlain.flip h1) (a.toPlain.flip h3)
    (a.toPlain.flip h2) (a.toPlain.flip h4)
  exact (a.meet _ _ hr).elim hxn hyn

lemma exclusive_size (u : X) : (#(G u):ℤ) ≤ #(alone G S u) + 2*(#S:ℤ) := by
  let U := fun i => (G u ∩ G i) \ S
  have hh : (#((S.erase u).biUnion U):ℤ) ≤ #S := by
    have hp (i : X) (hi : i ∈ S.erase u) : (1:ℤ) * (#(U i):ℤ) ≤ 1 := by
      have hv := a.free_out (Ne.symm (mem_erase.mp hi).1)
      simpa [U] using hv
    have hb := union_cap hp (by norm_num)
    have := card_le_card (erase_subset u S)
    omega
  have he : (#(G u \ S):ℤ) ≤ #(alone G S u) + (#((S.erase u).biUnion U):ℤ) := by
    apply cover_card
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    by_cases hc : G x ∩ S ⊆ {u}
    · exact Or.inl (mem_alone.mpr ⟨h1,h2,hc⟩)
    obtain ⟨i,hi,hn⟩ := not_subset.mp hc
    obtain ⟨hi,hs⟩ := mem_inter.mp hi
    rw [mem_singleton] at hn
    exact Or.inr (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hn,hs⟩,
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨h1,a.toPlain.flip hi⟩,h2⟩⟩)
  have := cut_bound (G u) S
  omega

lemma size_small : 10^20 * (#S:ℤ) ≤ q := by
  apply a.scale.sroom
  have := a.size; omega

lemma good_size (hu : Good q G S u) :
    (10^14-2)*q ≤ 10^14 * (#(alone G S u):ℤ) := by
  have := hu.small
  have := le_abs_self (f q G u)
  have := a.size_small
  have := a.exclusive_size u
  have := deg_f q G u
  omega

lemma alone_via (hr : 0 < R G v u) :
    ∑ x ∈ alone G S u, (#(miss G v ∩ G x):ℤ) ≤ (#(miss G v):ℤ) + 0 := by
  rw [via_count a.toPlain]
  have hs (i : X) (hi : i ∈ miss G v) : (#(G i ∩ alone G S u):ℤ) ≤ 1 := by
    have he : G i ∩ alone G S u ⊆ (G i ∩ G u) \ S := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨h2,h3,_⟩ := mem_alone.mp h2
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h1,h2⟩,h3⟩
    have hn : i ≠ u := fun h => not_missed hr (h ▸ hi)
    exact_mod_cast (card_le_card he).trans (a.free_out hn)
  simpa using isum_hi hs

lemma alone_disjoint : (↑S : Set X).PairwiseDisjoint (alone G S) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx,_,_⟩ := mem_alone.mp hx
  obtain ⟨_,_,hy⟩ := mem_alone.mp hy
  exact hij (mem_singleton.mp (hy (mem_inter.mpr ⟨a.toPlain.flip hx,hi⟩)))

lemma good_count {T : Finset X} (ht : T ⊆ S) (hn : ∀ u ∈ T, ¬Good q G S u) :
    (#T:ℤ) ≤ 10^19 := by
  have he (u) (hu : u ∈ T) :
      q ≤ 10^14*(|f q G u| + ∑ x ∈ alone G S u, posW q G x) := by
    have hh := hn u hu
    have hk : 0 ≤ ∑ x ∈ alone G S u, posW q G x := sum_nonneg fun _ _ => pos_nn _ _ _
    have hl := abs_nonneg (f q G u)
    by_contra! hp
    exact hh ⟨ht hu,by omega,by omega⟩
  have hs := isum_lo he
  rw [← mul_sum,sum_add_distrib,← sum_biUnion (a.alone_disjoint.subset ht)] at hs
  have hp := (weight_total (pos_nn q G) (T.biUnion (alone G S))).trans a.toDense.positive
  have ht' := (weight_total (fun i => abs_nonneg (f q G i)) T).trans a.toDense.mass
  have := a.scale.qp
  apply le_of_mul_le_mul_right _ a.scale.qp
  omega

end Screen



namespace Screen
variable (a : Screen q h m w G S)
include a

lemma unique_via (hx : x ∈ alone G S u) (hr : 0 < R G i x) :
    i ∈ G u ∧ R G i x = 1 ∧ ∃ y, around G u i y x := by
  obtain ⟨hx,_,hh⟩ := mem_alone.mp hx
  have hi := pos_R.mp hr
  have hw := a.free_out hi.1
  have ht := card_sdiff_add_card_inter (G i ∩ G x) S
  have hsub : (G i ∩ G x) ∩ S ⊆ {u} := fun y hy =>
    hh (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hy).1).2,(mem_inter.mp hy).2⟩)
  have hc := card_le_card hsub
  rw [card_singleton] at hc
  have hu : u ∈ G i ∩ G x := by
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < #((G i ∩ G x) ∩ S))
    exact (mem_singleton.mp (hsub hy)) ▸ (mem_inter.mp hy).1
  obtain ⟨h1,h2⟩ := mem_inter.mp hu
  have he := R_eq hr
  refine ⟨a.toPlain.flip h1,by omega,?_⟩
  have hne : ¬ G i ∩ G x ⊆ {u} := by
    intro h
    have := card_le_card h
    rw [card_singleton] at this
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp hne
  obtain ⟨hy,hz⟩ := mem_inter.mp hy
  rw [mem_singleton] at hn
  exact ⟨y,a.toPlain.flip h1,hy,a.toPlain.flip hz,h2,Ne.symm hn,hi.1⟩

lemma through_exclusive (i u : X) :
    10^14 * (∑ x ∈ alone G S u, R G i x) ≤ (if i ∈ G u then q else 0) := by
  let T := (alone G S u).filter fun x => 0 < R G i x
  have he : ∑ x ∈ alone G S u, R G i x = (#T:ℤ) := by
    have ht : ∑ x ∈ T, R G i x = ∑ x ∈ alone G S u, R G i x := by
      apply sum_subset (filter_subset _ _)
      intro x hx hn
      have hn' : ¬ 0 < R G i x := fun hh => hn (mem_filter.mpr ⟨hx,hh⟩)
      have := R_nn G i x
      omega
    rw [← ht]
    have hv (x) (hx : x ∈ T) : R G i x = 1 :=
      (a.unique_via (mem_filter.mp hx).1 (mem_filter.mp hx).2).2.1
    simp [sum_congr rfl hv]
  rw [he]
  by_cases hi : i ∈ G u
  · rw [ite_eq_left hi]
    let F := (squares G).filter fun z => z.1=u ∧ z.2.1=i
    have hs : T ⊆ F.image (fun z => z.2.2.2) := by
      intro x hx
      obtain ⟨_,_,y,hy⟩ := a.unique_via (mem_filter.mp hx).1 (mem_filter.mp hx).2
      exact mem_image.mpr ⟨(u,i,y,x),mem_filter.mpr ⟨in_squares.mpr hy,rfl,rfl⟩,rfl⟩
    have ht : #T ≤ #F := (card_le_card hs).trans card_image_le
    have hh : 10^14 * (#F:ℤ) ≤ q := a.light u i
    omega
  · rw [ite_eq_right hi]
    have ht : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hi (a.unique_via (mem_filter.mp hx).1 (mem_filter.mp hx).2).1
    simp [ht]

lemma burden_sum (hr : 0 < R G v u) :
    10^14 * (∑ x ∈ alone G S u, burden G v x) ≤ (R G v u+1)*q := by
  unfold burden load
  rw [sum_comm,mul_sum,← R_eq hr,inter_comm,card_inter_sum,sum_mul]
  apply sum_le_sum
  intro i _
  simp only [ite_mul,one_mul,zero_mul]
  apply le_trans _ (a.through_exclusive i u)
  exact le_of_eq (by simp_rw [flip_R G _ i])

lemma good_ineq (hu : Good q G S u) (hr : 0 < R G v u) :
    10^14 * (#(alone G S u):ℤ) * R G v u ≤
      10^14*(h + cp q G v + errors G v + (q-#(alone G S u))*f q G v +
          (R G v u+1)*posW q G v) + q + (R G v u+1)*q := by
  have hi := middle_sum a.toPlain a.sz hr (alone_sub G S u) (posW q G)
    (fun _ _ => pos_nn _ _ _) (fun _ _ => Or.inl (le_max_left _ _)) (a.alone_via hr)
  linarith only [hi,hu.local_mass,a.burden_sum hr]

lemma shifted (u v : X) :
    (q-#(alone G S u))*f q G v ≤ (1+2*(#S:ℤ)+|f q G u|)*|f q G v| := by
  have he : |q-(#(alone G S u):ℤ)| ≤ 1+2*(#S:ℤ)+|f q G u| := by
    have := a.exclusive_size u
    have := card_le_card (alone_sub G S u)
    have := deg_f q G u
    have := le_abs_self (f q G u)
    have := neg_le_abs (f q G u)
    rw [abs_le]
    constructor <;> omega
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
end Screen


end Removal

end
end HMY
