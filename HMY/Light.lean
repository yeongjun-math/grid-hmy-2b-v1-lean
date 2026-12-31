module

public import HMY.Rows

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def light (q : ℤ) (G : Board X X) := univ.filter fun i =>
  f q G i = 1 ∧ G i ⊆ miss G i ∧ 50*J q G i ≤ q ∧ 20*cp q G i ≤ 19*q

@[simp] lemma mem_light {i : X} : i ∈ light q G ↔
    f q G i = 1 ∧ G i ⊆ miss G i ∧ 50*J q G i ≤ q ∧ 20*cp q G i ≤ 19*q := by
  simp only [light,mem_filter,mem_univ,true_and]

lemma incident_away {i : X} (hn : G i ⊆ miss G i)
    {x j : X} (hx : x ∈ G i) (hj : j ∈ G i) : x ∉ G j :=
  fun he => not_missed hx he (hn hj)

lemma triangle_missed (g : Simple G) {i : X} (hn : ¬ G i ⊆ miss G i) :
    ∃ x y, x ∈ G i ∧ x ∈ G y ∧ i ∈ G y ∧ x ≠ y := by
  have hx : ∃ y ∈ G i, y ∉ miss G i := by
    by_contra! h
    exact hn (fun _ => h _)
  obtain ⟨y,hy,he⟩ := hx
  have hd : G i ∩ G y ≠ ∅ := fun e => he (mem_miss.mpr ⟨g.ne hy,e⟩)
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hd
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  exact ⟨x,y,ha,hb,g.flip hy,g.ne hb⟩

theorem light_independent (e : Bounds q h G) (g : Simple G)
    {i j : X} (hi : i ∈ light q G) (hj : j ∈ light q G) : j ∉ G i := by
  intro hij
  obtain ⟨fi,ht,hJ,_⟩ := mem_light.mp hi
  obtain ⟨fj,hs,_,hc⟩ := mem_light.mp hj
  let U := (G i).filter fun x => f q G x = 0
  let D := miss G j \ G j
  have hu : (#(G i) : ℤ) ≤ (#U : ℤ) + J q G i + 100 := by
    have he := split_row q G (G i)
    rw [← sym_J g.sym] at he
    have := e.high_bd
    unfold U
    omega
  have hd : (#D : ℤ) ≤ 1 + cp q G j := by
    have he := int_sub_card (miss G j) (G j)
    rw [inter_eq_right.mpr hs] at he
    have hp := e.miss_hi j
    rw [fj,mul_one] at hp
    unfold D
    unfold f at fj
    omega
  have hstep (x : X) (hx : x ∈ U) : 1 ≤ (#(G x ∩ D) : ℤ) := by
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    have hn := incident_away ht hx hij
    have hr := e.rev hn
    have hix : i ∈ miss G x ∩ G j := mem_inter.mpr ⟨miss_comm.mp (ht hx),g.flip hij⟩
    have hpos := card_pos.mpr (show (miss G x ∩ G j).Nonempty from ⟨i,hix⟩)
    rw [sym_r g.sym,sym_r g.sym] at hr
    have hcut : (#(miss G j ∩ G x) : ℤ) ≤ (#(G x ∩ D) : ℤ) + #(G x ∩ G j) := by
      apply cover_card
      intro t h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      by_cases ht : t ∈ G j
      · exact Or.inr (mem_inter.mpr ⟨h₂,ht⟩)
      · exact Or.inl (mem_inter.mpr ⟨h₂,mem_sdiff.mpr ⟨h₁,ht⟩⟩)
    have hne : x ≠ j := by intro he; rw [he] at hf; omega
    have := g.free x j hne
    unfold f at hf fj
    omega
  have hb := (isum_lo hstep).trans
    (weight_mono (w := fun x => (#(G x ∩ D) : ℤ)) (fun _ => Int.natCast_nonneg _)
      (filter_subset _ (G i)))
  have hiD : i ∉ D := fun h => (mem_sdiff.mp h).2 (g.flip hij)
  have hw := sum_miss g.free i D
  rw [g.sym,ite_eq_right hiD] at hw
  have := e.large
  unfold f at fi
  omega

def diagonal (B : Board X X) (T : Finset X) : Board X X :=
  fun i => if i ∈ T then insert i (B i) else B i
@[simp] lemma mem_diagonal {T : Finset X} {i x : X} :
    x ∈ diagonal B T i ↔ x ∈ B i ∨ (x=i ∧ i ∈ T) := by
  by_cases hi : i ∈ T <;> simp [diagonal,hi,or_comm]

lemma diag_sym (hs : dual B = B) (T : Finset X) : dual (diagonal B T) = diagonal B T := by
  apply sym_of_mem
  intro i x hi
  rw [mem_diagonal] at hi ⊢
  rcases hi with h | ⟨rfl,h⟩
  · exact Or.inl ((sym_mem hs).mp h)
  · exact Or.inr ⟨rfl,h⟩

lemma diag_enlarge (B : Board X X) (T : Finset X) : Enlarge B (diagonal B T) :=
  fun _ _ h => mem_diagonal.mpr (Or.inl h)

lemma diagonal_free (g : Simple G) {T : Finset X}
    (ht : ∀ i ∈ T, G i ⊆ miss G i)
    (hi : ∀ i ∈ T, ∀ j ∈ T, j ∉ G i) : Free (diagonal G T) := by
  apply free_extension g.free (diag_sym g.sym _) (fun i p => i ∈ T ∧ p = i)
  · intro i p hp hn
    exact Or.inl (((mem_diagonal.mp hp).resolve_left hn).symm)
  rintro i j p x ⟨hit,he⟩ hij hpx hix hjp hjx
  subst p
  have hxi := (mem_diagonal.mp hix).resolve_right (fun h => hpx h.1.symm)
  have hji := g.flip ((mem_diagonal.mp hjp).resolve_right (fun h => hij h.1))
  rcases mem_diagonal.mp hjx with h|⟨_,h⟩
  · exact not_missed hxi h (ht i hit hji)
  · exact hi i hit j h hji

lemma f_diagonal (g : Simple G) (q : ℤ) (T : Finset X) (i : X) :
    f q (diagonal G T) i = f q G i - if i ∈ T then 1 else 0 := by
  by_cases hi : i ∈ T <;> simp [f,diagonal,hi,g.diag]
  omega

structure Looped (G B : Board X X) : Prop where
  simple : Simple G
  free : Free B
  sym : dual B = B
  en : Enlarge G B
  off : ∀ ⦃i x⦄, x ∈ B i → x ≠ i → x ∈ G i

lemma light_looped (g : Simple G) (e : Bounds q h G) : Looped G (diagonal G (light q G)) :=
  ⟨g,diagonal_free g (fun _ hi => (mem_light.mp hi).2.1)
    (fun _ hi _ hj => light_independent e g hi hj),diag_sym g.sym _,diag_enlarge _ _,
    fun _ _ h hn => (mem_diagonal.mp h).resolve_right (fun he => hn he.1)⟩

lemma Looped.path (l : Looped G B) (ex : Exchange G) {i p : X}
    (hn : p ∉ B i) (hne : i ≠ p) : 0 < paths B i p := by
  obtain ⟨x,y,hi,hx,hp⟩ := has_path.mp
    (ex.path l.simple hne (fun h => hn (l.en _ h)))
  exact has_path.mpr ⟨x,y,l.en _ hi,l.en _ hx,l.en _ hp⟩


end
end HMY
