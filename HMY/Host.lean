module

public import HMY.Recovery
public import HMY.SquareCount
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {H Q : Board X X}

/-- The C₄-free graph retained by the score comparison and its path test.
The input H itself need not be free. -/
structure Comparison (q : ℤ) (G H : Board X X) : Prop where
  simple : Simple G
  plain : Plain H
  ex : Exchange G
  high : 20*(target q + 2 - marks G) ≤ q
  cheap : ∀ A, Enlarge A G → ∀ x y, y ∈ H x → y ∉ A x → 5 * paths A x y ≤ q

lemma SplitSets.flip {i w : X} {S T : Finset X} (a : SplitSets q G i w S T) :
    SplitSets q G w i T S :=
  ⟨a.ne.symm,a.right,a.left,a.extR,a.extL,a.dj.symm,a.costR,a.costL,
    fun x hx y hy => by rw [inter_comm]; exact a.cross y hy x hx⟩

namespace Comparison
variable (d : Comparison q G H)
include d

lemma tight_case (t : Tight q h G B) : Enlarge H G := by
  intro x y hy
  by_contra hn
  have := t.simple_rich (d.plain.ne hy).symm hn
  have := d.cheap G (fun _ => Subset.refl _) x y hy hn
  have := t.w.base
  omega

lemma low_case (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    {w : X} (hw : 10*(#(G w):ℤ) ≤ q) :
    ∃ Q, AwayPlane q w Q ∧ Enlarge (mute H w) Q := by
  have hq := r.large.base
  have hh := d.high
  have he := mute_count d.simple w
  obtain ⟨Q,p,en⟩ := lift_stability (d.simple.muted w) r sz (mute_self _ _) (by omega)
  refine ⟨Q,p,?_⟩
  intro x y hy
  obtain ⟨hy,hxw,hyw⟩ := mem_mute.mp hy
  by_contra hn
  have hp := p.rich hxw hyw (d.plain.ne hy).symm hn
  have hc := d.cheap _ (mute_en G w) x y hy (fun h => hn (en x h))
  have hd := path_decrease en p.simple.free hn
  have := p.cap
  omega

lemma split_case (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    {i w : X} {S T : Finset X} (a : SplitSets q G i w S T) (order : #T ≤ #S) :
    ∃ Q, AwayPlane q w Q ∧ Enlarge (mute H w) Q := by
  let M := merge G i w S T
  let A := commonBoard G M
  have g := d.simple
  have m : Simple M := a.simple g
  have b : Simple A := common_simple g m
  have ag : Enlarge A G := fun _ => inter_subset_left
  have am : Enlarge A M := fun _ => inter_subset_right
  have hm : mute M i = core G i w := a.old g
  have old : Enlarge (mute M i) A := by
    intro x y h
    have hv := mute_en M i x h
    rw [hm] at h
    exact mem_inter.mpr ⟨core_en G i w _ h,hv⟩
  have hq := r.large.base
  have hh := d.high
  have hcost : 1000*(marks G - marks M) ≤ q := a.near_marks g (by omega)
  obtain ⟨Q,p,en⟩ := lift_stability m r sz (a.isolated g) (by omega)
  have hc := p.cap
  have ha (y : X) (hy : y ≠ w) : q ≤ 3*(#(A y):ℤ) := by
    by_cases he : y=i
    · subst y
      have ht : M i = S ∪ T := star_new (core_i _ _ _)
      have hs : S ⊆ A i := subset_inter a.left (by rw [ht]; exact subset_union_left)
      have := card_le_card hs
      have hm' := deg_loss en i
      have hi := p.deg i a.ne
      rw [ht,card_union_of_disjoint a.dj] at hm'
      omega
    have hn : M y ⊆ insert i (A y) := by
      intro z hz
      by_cases h : z=i
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (old _ (mem_mute.mpr ⟨hz,he,h⟩))
    have := card_le_card hn
    have := card_insert_le i (A y)
    have := p.deg y hy
    have := deg_loss en y
    omega
  have step {x y : X} (hx : x ≠ w) (hy : y ≠ w) (hi : x ≠ i) (hp : y ∈ H x) :
      y ∈ Q x := by
    by_contra hn
    have h₁ : y ∉ M x := fun h => hn (en x h)
    have h₂ : y ∉ A x := fun h => h₁ (am x h)
    have hr := merge_r m p en hy hx (d.plain.ne hp) (fun h => hn (p.simple.flip h))
    rw [sym_r m.sym] at hr
    have hr' := cut_star_r m b am old hi h₁
    rw [sym_r m.sym,sym_r b.sym] at hr'
    have he := d.cheap _ ag x y hp h₂
    rw [paths_eq b.free h₂,b.sym,sym_r b.sym] at he
    have := ha y hy
    omega
  refine ⟨Q,p,?_⟩
  intro x y hy
  obtain ⟨hy,hxw,hyw⟩ := mem_mute.mp hy
  by_cases hi : x=i
  · subst x
    exact p.simple.flip (step hyw hxw (d.plain.ne hy) (d.plain.flip hy))
  exact step hxw hyw hi hy
end Comparison


end
end HMY
