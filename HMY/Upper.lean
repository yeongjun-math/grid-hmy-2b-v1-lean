module

public import HMY.Colors

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- Diameter-two attachment bound, in directed marks. -/
theorem attachment {w : X} {Q : Board X X} (p : AwayPlane q w Q)
    (g : Simple G) (en : Enlarge (mute G w) Q) : marks G ≤ marks Q + 4 := by
  let A := mute G w
  let T := G w
  let F := sheet Q \ sheet A
  have a : Simple A := g.muted w
  have hs (i j : X) (h : (i,j) ∈ F) : (j,i) ∈ F := by
    obtain ⟨hh,hn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_sheet.mpr (p.simple.flip (mem_sheet.mp hh)),
      fun he => hn (mem_sheet.mpr (a.flip (mem_sheet.mp he)))⟩
  have ht : uniqueTouch A T := one_touch g w
  obtain ⟨c,hc,hc'⟩ := initial_colors ht
  obtain ⟨d,hd,he,hu⟩ := merge_colors F hs T c
  have hd' : Coherent A T d := fun x hx y hy h => hd x y (hc x hx y hy h)
  have h₂ := only_two_colors (c := d) a ht (fun _ hx _ hy =>
    color_pairs p a ht (g.diag w) hd' he hx hy)
  have h₃ : (#(discord F c) : ℤ) ≤ loss Q A :=
    Int.ofNat_le.mpr (card_le_card (filter_subset _ _))
  rw [hc'] at hu
  have h₄ := marks_diff A Q
  have h₅ : loss A Q = 0 := loss_enlarge en
  have h₆ : marks A = marks G - 2*(#T : ℤ) := mute_count g w
  omega

lemma low_cap (g : Simple G) (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1+1)
    (hm : target q ≤ marks G) {w : X} (hl : 10*(#(G w) : ℤ) ≤ q) :
    marks G ≤ target q+4 := by
  have hh : 4*(target q - marks (mute G w)) ≤ q := by rw [mute_count g]; omega
  obtain ⟨Q,p,en⟩ := lift_stability (g.muted w) r sz (mute_self _ _) hh
  have := attachment p g en
  have := p.cap
  omega

lemma marks_even (g : Simple G) : ∃ k : ℤ, marks G = 2*k := by
  simpa [marks] using degree_even_on g.sym univ (fun i _ => g.diag i)

/-- The upper bound of He, Ma and Yang in full, with a slightly wider
arithmetic hypothesis. A simple graph is encoded by its finite neighbor sets.
The count of directed marks is twice the number of edges. -/
theorem upper (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1+1) (g : Simple G) :
    marks G ≤ q*(q+1)^2 + 4 := by
  by_contra! h
  obtain ⟨A,a,ex,hg⟩ := marks_best G g
  obtain ⟨m,hm⟩ := marks_even a
  have ht : ∃ s : ℤ, target q = 2*s := by
    obtain ⟨t,et⟩ := r.even
    refine ⟨t*(q+1)^2,?_⟩
    unfold target
    rw [et]
    ring
  obtain ⟨s,hs⟩ := ht
  change target q + 4 < marks G at h
  have hhigh : target q + 6 ≤ marks A := by omega
  have htot : deficit q A ≤ 2*q-4 := by
    rw [deficit_eq,sz]
    unfold target at hhigh
    linarith
  by_cases dm : ∀ i, q < 10*(#(A i) : ℤ)
  · rcases structural_bound a ex r sz (by decide) (by decide) htot dm with
      ⟨i,w,S,T,hp⟩|⟨he,_⟩
    · have := split_cap a r sz (by omega) dm hp
      omega
    · omega
  · push Not at dm
    obtain ⟨w,hw⟩ := dm
    have := low_cap a r sz (by omega) hw
    omega

theorem upper_eventual :
    ∃ n : ℤ, ∀ q : ℤ, n ≤ q → 4 ∣ q →
      ∀ (X : Type) [Fintype X] [DecidableEq X],
        (Fintype.card X : ℤ) = q^2+q+2 → ∀ G : Board X X,
        dual G = G → (∀ i, i ∉ G i) → Free G → marks G ≤ q*(q+1)^2 + 4 := by
  obtain ⟨n,hn⟩ := eventually_large
  refine ⟨n,?_⟩
  intro q hq h4 X _ _ sz G hs hd hf
  exact upper (Arith.ofFour (hn q hq) h4) (by omega) ⟨hs,hd,hf⟩


end
end HMY
