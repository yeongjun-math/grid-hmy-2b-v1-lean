module

public import HMY.Tolls

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {T R : Finset X} {x y z : X}

/-- At the upper edge count, the absolute points are precisely one open
neighborhood. The absence of an embedding hypothesis here is useful. -/
lemma PlaneData.nucleus (p : PlaneData q G B) (hu : marks G = target q) :
    ∃ z, G z = loops B := by
  have hq := p.large
  have hs := p.size
  have hb : (#(loops B):ℤ) = q+1 := by have := p.deficit_abs; omega
  have : Nonempty X := Fintype.card_pos_iff.mp (by nlinarith)
  obtain ⟨z,_,hz⟩ := exists_max_image univ (loopNbr B) univ_nonempty
  have ht (i : X) (hi : i ∈ univ) :
      pairs (touch B (loops B) i) ≤ ((loopNbr B i:ℤ)-1)*(loopNbr B z:ℤ) := by
    have he : touch B (loops B) i = (loopNbr B i:ℤ) := by rw [touch,loopNbr,inter_comm]
    have hm := abs_min p.l.sym p.l.free p.reg p.size p.even i
    rw [he,pairs,mul_comm]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hz i hi)) (by omega)
  have he := sum_le_sum ht
  rw [← toll,p.toll_full,← sum_mul,sum_sub_distrib,loop_total p.reg,sum_const,nsmul_eq_mul,
    card_univ,hs,hb,pairs] at he
  have hl : loops B ⊆ B z := by
    have h : #(loops B) ≤ loopNbr B z := by
      by_contra! hh
      have hm : (loopNbr B z:ℤ) ≤ q := by omega
      nlinarith
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h)
  have hr := p.reg.1 z
  unfold f at hr
  have heq : loops B = B z := eq_of_subset_of_card_le hl (by omega)
  have hn : z ∉ B z := by
    intro hz
    have he' := single_absolute p.l.free p.l.sym hz
    rw [← heq,inter_self] at he'
    rw [he',card_singleton] at hb
    omega
  refine ⟨z,?_⟩
  rw [heq]
  exact Subset.antisymm (p.l.en _) (fun _ h => p.l.off h (fun e => hn (e ▸ h)))

lemma Looped.no_triangle (l : Looped G B) (hx : x ∈ loops B)
    (hy : y ∈ G x) (hz : z ∈ G x) (hyz : z ∈ G y) : False := by
  have g := l.simple
  have h := l.free.rect (g.ne hy).symm (mem_loops.mp hx) (l.en _ hz)
    (l.en _ (g.flip hy)) (l.en _ hyz)
  exact g.ne hz h.symm

lemma Looped.none_absolute (l : Looped G B) (hx : x ∈ loops B) (hy : y ∈ G x) :
    y ∉ loops B := by
  intro hj
  have h := single_absolute l.free l.sym (mem_loops.mp hx)
  exact l.simple.ne hy (mem_singleton.mp (h ▸ mem_inter.mpr ⟨hj,l.en _ hy⟩ : y ∈ ({x}:Finset X)))

lemma Looped.touch_zero (l : Looped G B) (T : Finset X) (hx : x ∈ loops B) :
    touch G (T ∩ loops B) x = 0 := by
  have he : G x ∩ (T ∩ loops B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact l.none_absolute hx (mem_inter.mp hy).1 (mem_inter.mp (mem_inter.mp hy).2).2
  simp [touch,he]

lemma abs_inc (l : Looped G B) (hz : G z = loops B) (hR : R ⊆ T)
    (hR' : Disjoint R (loops B)) (hn : z ∉ T ∨ z ∈ R)
    (hh : incSum G R (T ∩ loops B) ≤ (#(T ∩ loops B):ℤ)) :
    incSum G T (T ∩ loops B) ≤ (#T:ℤ)-#R := by
  let U := T ∩ loops B
  have hr : R ⊆ T \ U := by
    intro i hi
    exact mem_sdiff.mpr ⟨hR hi,fun h => disjoint_left.mp hR' hi (mem_inter.mp h).2⟩
  have hU : U ⊆ T := inter_subset_left
  have he : incSum G T U = incSum G (T \ U) U := by
    symm
    apply sum_subset sdiff_subset
    intro i hi h
    have hl : i ∈ U := by by_contra hu; exact h (mem_sdiff.mpr ⟨hi,hu⟩)
    exact l.touch_zero T (mem_inter.mp hl).2
  have ha := sum_sdiff (f:=touch G U) hr
  have hm (i : X) (hi : i ∈ (T \ U) \ R) : touch G U i ≤ 1 := by
    obtain ⟨hi,hn'⟩ := mem_sdiff.mp hi
    have hne : i ≠ z := by
      rintro rfl
      exact hn.elim (fun h => h (mem_sdiff.mp hi).1) hn'
    have hu : U ⊆ G z := by rw [hz]; exact inter_subset_right
    unfold touch
    exact_mod_cast (show #(G i ∩ U) ≤ 1 from
      (card_le_card (inter_subset_inter (Subset.refl _) hu)).trans (l.simple.free i z hne))
  have := isum_hi hm
  have := card_sdiff_add_card_eq_card hr
  have := card_sdiff_add_card_eq_card hU
  change incSum G T U ≤ _
  rw [he]
  change incSum G R U ≤ (#U:ℤ) at hh
  unfold incSum at *
  omega

lemma tree_estimate (l : Looped G B) (hz : G z = loops B) (hT : T.Nonempty) :
    incSum G T (T ∩ loops B) ≤ (#T:ℤ)-1 := by
  by_cases hr : T \ loops B = ∅
  · have hz' : incSum G T (T ∩ loops B) = 0 :=
      sum_eq_zero fun i hi => l.touch_zero T (sdiff_eq_empty_iff_subset.mp hr hi)
    have := card_pos.mpr hT
    omega
  have hv : ∃ x ∈ T, x ∉ loops B ∧ (z ∉ T ∨ z=x) := by
    by_cases he : z ∈ T
    · exact ⟨z,he,by rw [← hz]; exact l.simple.diag _,Or.inr rfl⟩
    obtain ⟨x,h⟩ := ne_empty_iff_nonempty.mp hr
    exact ⟨x,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,Or.inl he⟩
  obtain ⟨x,hx,hl,hn⟩ := hv
  have he := abs_inc l hz (singleton_subset_iff.mpr hx)
    (disjoint_singleton_left.mpr hl) (hn.imp_right (fun e => mem_singleton.mpr e))
    (by
      rw [incSum,sum_singleton]
      exact Int.ofNat_le.mpr (card_le_card inter_subset_right))
  simpa using he

lemma broken_tree (l : Looped G B) (hz : G z = loops B) (hn : z ∉ T)
    (hx : x ∈ T) (hy : y ∈ T) (hxy : y ∈ G x) (u : X) (hu : u ∈ G x ∩ G y) :
    incSum G T (T ∩ loops B) ≤ (#T:ℤ)-2 := by
  obtain ⟨hux,huy⟩ := mem_inter.mp hu
  have nx : x ∉ loops B := fun h => l.no_triangle h hxy hux huy
  have ny : y ∉ loops B := fun h => l.no_triangle h (l.simple.flip hxy) huy hux
  have nu : u ∉ loops B :=
    fun h => l.no_triangle h (l.simple.flip hux) (l.simple.flip huy) hxy
  have hne := (l.simple.ne hxy).symm
  have dj : Disjoint ({x,y}:Finset X) (loops B) := by simp [nx,ny]
  have hsub : ({x,y}:Finset X) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
  let U := T ∩ loops B
  have hd : G x ∩ U ∩ (G y ∩ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    have he := l.simple.free.rect hne (mem_inter.mp h₁).1 hux (mem_inter.mp h₂).1 huy
    exact nu (he ▸ (mem_inter.mp (mem_inter.mp h₁).2).2)
  have ht : incSum G {x,y} U ≤ (#U:ℤ) := by
    rw [incSum,sum_insert (by simpa using hne),sum_singleton,touch,touch]
    have := two_in (show G x ∩ U ⊆ U from inter_subset_right)
      (show G y ∩ U ⊆ U from inter_subset_right)
    rw [hd,card_empty] at this
    omega
  have h := abs_inc l hz hsub dj (Or.inl hn) ht
  simpa [hne] using h


end
end HMY
