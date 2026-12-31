module

public import HMY.CountAdded
public import HMY.Nucleus
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

lemma lost_start (g : Simple G) (hn : j ∉ G i) (u : X) :
    #((chainSet G i j).filter (fun p => p.1=u)) ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x,y⟩ hp ⟨x',y'⟩ ht
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  change x=u at hp'
  change x'=u at ht'
  subst x x'
  obtain ⟨hx,hy,h1⟩ := mem_chain.mp hp
  obtain ⟨_,hy',h2⟩ := mem_chain.mp ht
  have hne : u ≠ j := fun h => hn (h ▸ (show u ∈ G i from hx))
  exact Prod.ext rfl (g.free.rect hne h1 h2 hy hy')

lemma lost_end (g : Simple G) (hn : j ∉ G i) (u : X) :
    #((chainSet G i j).filter (fun p => p.2=u)) ≤ 1 := by
  let F := (chainSet G i j).filter fun p => p.2=u
  have he : F ⊆ ((chainSet G j i).filter (fun p => p.1=u)).image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,hy⟩ := mem_filter.mp hp
    obtain ⟨hx,hz,h⟩ := mem_chain.mp hp
    exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_chain.mpr ⟨hz,hx,g.flip h⟩,hy⟩,rfl⟩
  exact ((card_le_card he).trans card_image_le).trans (lost_start g (fun h => hn (g.flip h)) u)

lemma cut_paths (g : Simple G) (hi : i ≠ u) (hj : j ≠ u) :
    paths G i j - paths (mute G u) i j ≤
      (#((chainSet G i j).filter (fun p => p.1=u)):ℤ) +
      #((chainSet G i j).filter (fun p => p.2=u)) := by
  rw [← chain_card g.plain,← chain_card (g.muted u).plain]
  have ha := chain_sub (mute_en G u) i j
  rw [← Int.natCast_sub (card_le_card ha),← card_sdiff_of_subset ha]
  apply cover_card
  intro p hp
  obtain ⟨hp,hn'⟩ := mem_sdiff.mp hp
  by_cases h : p.1=u
  · exact Or.inl (mem_filter.mpr ⟨hp,h⟩)
  right
  refine mem_filter.mpr ⟨hp,?_⟩
  by_contra ht
  obtain ⟨hx,hy,hz⟩ := mem_chain.mp hp
  exact hn' (mem_chain.mpr ⟨mem_mute.mpr ⟨hx,hi,h⟩,mem_mute.mpr ⟨hy,hj,ht⟩,
    mem_mute.mpr ⟨hz,h,ht⟩⟩)

namespace PlaneData
variable (p : PlaneData q Q B)
include p

lemma degree_point (x : X) :
    (#(Q x):ℤ) + (if x ∈ loops B then (1:ℤ) else 0) = q+1 := by
  have he := touch_loop (T:=univ) p.l x
  have ht := p.reg.1 x
  unfold f at ht
  simp only [touch,inter_univ,univ_inter] at he
  omega

lemma abs_degree (hx : x ∈ loops B) : (#(Q x):ℤ) = q := by
  have he := p.degree_point x
  rw [ite_eq_left hx] at he
  omega

lemma ordinary_paths (hi : i ≠ j) (hn : j ∉ Q i) (hj : j ∉ loops B) :
    q ≤ paths Q i j := by
  have g := p.l.simple
  have he := p.degree_point j
  rw [ite_eq_right hj] at he
  have hs : miss Q i ∩ Q j ⊆ Q i ∩ Q j := by
    intro z hz
    obtain ⟨hm,hz⟩ := mem_inter.mp hz
    obtain ⟨hne,he⟩ := mem_miss.mp hm
    refine mem_inter.mpr ⟨?_,hz⟩
    by_contra ht
    exact (ne_empty_iff_nonempty.mpr (p.polar.diameter hne.symm ht)) he
  have := (card_le_card hs).trans (g.free i j hi)
  rw [paths_eq g.free hn,g.sym,sym_r g.sym]
  omega

lemma both_absolute (hi : i ≠ j) (hx : i ∈ loops B) (hy : j ∈ loops B) :
    paths Q i j = q-1 := by
  have g := p.l.simple
  have hn : j ∉ Q i := fun h => p.l.none_absolute hx h hy
  have hl := p.polar.rich hi hn
  obtain ⟨z,hz⟩ := p.polar.diameter hi hn
  obtain ⟨hz,hj⟩ := mem_inter.mp hz
  have hm : z ∈ miss Q i := by
    apply mem_miss.mpr
    refine ⟨g.ne hz,?_⟩
    apply eq_empty_of_forall_notMem
    intro y hh
    exact p.l.no_triangle hx hz (mem_inter.mp hh).1 (mem_inter.mp hh).2
  have hp := card_pos.mpr (show (miss Q i ∩ Q j).Nonempty from ⟨z,mem_inter.mpr ⟨hm,hj⟩⟩)
  rw [paths_eq g.free hn,g.sym,sym_r g.sym,p.abs_degree hy] at hl ⊢
  omega

lemma equality_paths (hi : i ≠ j) (hn : j ∉ Q i) (ht : paths Q i j = q-1) :
    i ∈ loops B ∧ j ∈ loops B := by
  constructor
  · by_contra h
    have he := p.ordinary_paths hi.symm (fun h => hn (p.l.simple.flip h)) h
    rw [path_sym p.l.simple.plain] at he
    omega
  · by_contra h
    have := p.ordinary_paths hi hn h
    omega

lemma punctured_rich (hi : i ≠ u) (hj : j ≠ u) (he : i ≠ j) (hn : j ∉ Q i) :
    q-3 ≤ paths (mute Q u) i j := by
  have := cut_paths p.l.simple hi hj
  have := lost_start p.l.simple hn u
  have := lost_end p.l.simple hn u
  have := p.polar.rich he hn
  omega

lemma punctured_abs (hu : u ∈ loops B) (hi : i ≠ u) (hj : j ≠ u) (he : i ≠ j)
    (hn : j ∉ Q i) : q-1 ≤ paths (mute Q u) i j := by
  have g := p.l.simple
  have hk := cut_paths g hi hj
  have hl := lost_start g hn u
  have hr := lost_end g hn u
  have h0 := p.polar.rich he hn
  by_cases h1 : u ∈ Q i
  · have hm := p.ordinary_paths he.symm (fun h => hn (g.flip h))
      (p.l.none_absolute hu (g.flip h1))
    rw [path_sym g.plain] at hm
    have hn' : (chainSet Q i j).filter (fun p => p.2=u) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      change y=u at hy
      subst y
      obtain ⟨hx,_,hh⟩ := mem_chain.mp hx
      exact p.l.no_triangle hu (g.flip h1) (g.flip hh) hx
    rw [hn',card_empty] at hk
    omega
  have hv : (chainSet Q i j).filter (fun p => p.1=u) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    change x=u at hy
    subst x
    exact h1 (mem_chain.mp hx).1
  rw [hv,card_empty] at hk
  by_cases h2 : u ∈ Q j
  · have := p.ordinary_paths he hn (p.l.none_absolute hu (g.flip h2))
    omega
  have hw : (chainSet Q i j).filter (fun p => p.2=u) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    change y=u at hy
    subst y
    exact h2 (mem_chain.mp hx).2.1
  rw [hw,card_empty] at hk
  omega

end PlaneData


end
end HMY
