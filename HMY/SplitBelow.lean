module

public import HMY.OrderMinus
public import HMY.SplitBound
public import HMY.TwoCharges
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

lemma split_below (g : Simple G) (r : Arith q) (sz : (Fintype.card X : ℤ) = q^2+q+1)
    (hm : target q - 2*q ≤ marks G) (dm : ∀ i, q < 10*(#(G i) : ℤ))
    {i w : X} {S T : Finset X} (a : SplitSets q G i w S T) :
    marks G ≤ target q - 2*q + 4 := by
  let M := merge G i w S T
  have m : Simple M := a.simple g
  have hq := r.large.base
  have hcost : 1000 * (marks G - marks M) ≤ q := a.near_marks g (by omega)
  obtain ⟨Q,p,en⟩ := punctured_stability m r sz (w := w) (a.isolated g) (by omega)
  have h1 := a.costL
  have h2 := a.costR
  have h3 := dm i
  have h4 := dm w
  have hc := p.puncture_cap r w
  have old : mute M i = core G i w := a.old g
  have ht : M i = S ∪ T := star_new (core_i _ _ _)
  have gap {z : X} (zi : z ≠ i) (zw : z ≠ w) (hn : z ∉ mute Q w i) :
      HMY.r M z i ≤ 4 + (marks (mute Q w) - marks M) := by
    have hh := p.puncture_rich a.ne zw zi.symm hn
    have hp := path_decrease en (p.simple.muted w).free hn
    have ha := p.max_deg i
    have := card_le_card ((en i).trans (mute_en Q w i))
    have hz : i ∉ M z := fun e => hn (en _ (m.flip e))
    rw [sym_paths m.sym,paths_eq m.free hz,m.sym] at hp
    omega
  have hs : (G i).erase w ⊆ mute Q w i := by
    intro z hz
    obtain ⟨hzw,hz⟩ := mem_erase.mp hz
    exact recover_using g m en old (Or.inl rfl) a.left
      (by rw [ht]; exact subset_union_left)
      (fun hn => (gap (g.ne hz) hzw hn).trans_lt (by omega)) hz (g.ne hz) hzw
  have hu : (G w).erase i ⊆ mute Q w i := by
    intro z hz
    obtain ⟨hzi,hz⟩ := mem_erase.mp hz
    exact recover_using g m en old (Or.inr rfl) a.right
      (by rw [ht]; exact subset_union_right)
      (fun hn => (gap hzi (g.ne hz) hn).trans_lt (by omega)) hz hzi (g.ne hz)
  have hh := external_count g a.ne (mute Q w) hs hu
  have hb := marks_mono (mute_mono en i)
  rw [old,mute_count (p.simple.muted w)] at hb
  omega

end
end HMY
