module

public import HMY.Deletion

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma mute_id {w : X} (g : Simple G) (h : G w = ∅) : mute G w = G := by
  funext i
  ext p
  rw [mem_mute]
  refine ⟨And.left,fun hp => ⟨hp,?_,?_⟩⟩
  · intro he
    rw [he,h] at hp
    exact notMem_empty p hp
  · intro he
    have ht := g.flip hp
    rw [he,h] at ht
    exact notMem_empty i ht

def starOn (G : Board X X) (i : X) (S : Finset X) : Board X X :=
  fun x => univ.filter fun y => y ∈ G x ∨ (x=i ∧ y ∈ S) ∨ (y=i ∧ x ∈ S)

@[simp] lemma mem_starOn {S : Finset X} {i x y : X} :
    y ∈ starOn G i S x ↔ y ∈ G x ∨ (x=i ∧ y ∈ S) ∨ (y=i ∧ x ∈ S) := by
  simp only [starOn,mem_filter,mem_univ,true_and]

lemma star_new {i : X} {S : Finset X} (hi : G i = ∅) :
    starOn G i S i = S := by
  ext x
  simp only [mem_starOn,hi,notMem_empty,false_or,true_and]
  grind

lemma star_mute (G : Board X X) (i : X) (S : Finset X) :
    mute (starOn G i S) i = mute G i := by
  funext x
  ext y
  simp only [mem_mute,mem_starOn]
  grind

lemma star_simple (g : Simple G) {i : X} (hi : G i = ∅) {S : Finset X} (hn : i ∉ S)
    (hp : Packing G S) : Simple (starOn G i S) := by
  have hs : dual (starOn G i S) = starOn G i S := by
    apply sym_of_mem
    intro x y h
    rw [mem_starOn] at h ⊢
    exact h.imp (fun e => g.flip e) Or.symm
  refine ⟨hs,?_,?_⟩
  · intro x hx
    rcases mem_starOn.mp hx with h|⟨e,h⟩|⟨e,h⟩
    · exact g.diag _ h
    · exact hn (e ▸ h)
    · exact hn (e ▸ h)
  · apply free_extension g.free hs (fun x p => x=i ∧ p ∈ S)
    · exact fun _ _ h he => (mem_starOn.mp h).resolve_left he
    rintro a j p x ⟨e,ht⟩ hij hpx hix hjp hjx
    subst a
    rw [star_new hi] at hix
    have h₁ : p ∈ G j := (mem_starOn.mp hjp).resolve_right
      (fun h => h.elim (fun he => hij he.1.symm) (fun he => hn (he.1 ▸ ht)))
    have h₂ : x ∈ G j := (mem_starOn.mp hjx).resolve_right
      (fun h => h.elim (fun he => hij he.1.symm) (fun he => hn (he.1 ▸ hix)))
    exact disj_at (hp p ht x hix hpx) (g.flip h₁) (g.flip h₂)

def core (G : Board X X) (i w : X) : Board X X := mute (mute G w) i
def merge (G : Board X X) (i w : X) (S T : Finset X) :=
  starOn (core G i w) i (S ∪ T)
@[simp] lemma core_i (G : Board X X) (i w : X) : core G i w i = ∅ := mute_self _ _
@[simp] lemma core_w (G : Board X X) (i w : X) : core G i w w = ∅ := by
  ext x; simp [core]
lemma core_en (G : Board X X) (i w : X) : Enlarge (core G i w) G :=
  (mute_en _ _).trans (mute_en _ _)
lemma core_ub (g : Simple G) (i w : X) :
    marks G ≤ marks (core G i w) + 2*((#(G i) : ℤ) + #(G w)) := by
  have := card_le_card (mute_en G w i)
  rw [core,mute_count (g.muted w),mute_count g]
  omega

namespace SplitSets
variable {i w : X} {S T : Finset X} (a : SplitSets q G i w S T) (g : Simple G)
include a g
lemma old_packing : Packing (core G i w) (S ∪ T) := by
  intro x hx y hy hne
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  have hzx := core_en G i w _ h₁
  have hzy := core_en G i w _ h₂
  have hzi := (mem_mute.mp h₁).2.2
  have hzw := (mem_mute.mp (mem_mute.mp h₁).1).2.2
  rcases mem_union.mp hx with ha|ha <;> rcases mem_union.mp hy with hb|hb
  · exact hzi (g.free.rect hne hzx (g.flip (a.left ha)) hzy (g.flip (a.left hb)))
  · exact disj_at (a.cross x ha y hb) hzx hzy
  · exact disj_at (a.cross y hb x ha) hzy hzx
  · exact hzw (g.free.rect hne hzx (g.flip (a.right ha)) hzy (g.flip (a.right hb)))

lemma not_i : i ∉ S ∪ T := fun h =>
  (mem_union.mp h).elim (fun he => g.diag _ (a.left he)) a.extR

lemma not_w : w ∉ S ∪ T := fun h =>
  (mem_union.mp h).elim a.extL (fun he => g.diag _ (a.right he))

lemma simple : Simple (merge G i w S T) :=
  star_simple ((g.muted w).muted i) (core_i _ _ _) (a.not_i g) (a.old_packing g)

lemma isolated : merge G i w S T w = ∅ := by
  ext y
  simp only [merge,mem_starOn,core_w,notMem_empty,a.ne.symm,not_w a g]
  simp

lemma old : mute (merge G i w S T) i = core G i w := by
  rw [merge,star_mute]
  exact mute_id ((g.muted w).muted i) (core_i _ _ _)

lemma count : marks (merge G i w S T) =
    marks (core G i w) + 2*((#S : ℤ) + #T) := by
  have ht := mute_count (a.simple g) i
  rw [a.old g] at ht
  have hm : merge G i w S T i = S ∪ T := star_new (core_i _ _ _)
  rw [hm,card_union_of_disjoint a.dj] at ht
  omega

lemma near_marks (hq : 0 ≤ q) :
    1000 * (marks G - marks (merge G i w S T)) ≤ q := by
  rw [a.count g]
  have := core_ub g i w
  have := a.costL
  have := a.costR
  omega

end SplitSets


end
end HMY
