module

public import HMY.Equality
public import HMY.PruneOne

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {H : Board X X}

lemma degree_change (h : Plain H) (g : Plain G) (x : X) :
    2*(#(H x):ℤ) ≤ 2*(#(G x):ℤ) + loss H G := by
  let S := H x \ G x
  have hn : x ∉ S := fun e => h.diag _ (mem_sdiff.mp e).1
  have he : arrows x S ⊆ sheet H \ sheet G := by
    rintro ⟨i,j⟩ hi
    rcases mem_arrows.mp hi with ⟨rfl,e⟩|⟨rfl,e⟩
    · exact mem_sdiff.mpr ⟨mem_sheet.mpr (mem_sdiff.mp e).1,fun hn =>
        (mem_sdiff.mp e).2 (mem_sheet.mp hn)⟩
    · exact mem_sdiff.mpr ⟨mem_sheet.mpr (h.flip (mem_sdiff.mp e).1),fun hn =>
        (mem_sdiff.mp e).2 (g.flip (mem_sheet.mp hn))⟩
  have ht : (#(arrows x S):ℤ) ≤ loss H G := Int.ofNat_le.mpr (card_le_card he)
  rw [arrows_card _ _ hn] at ht
  have := cut_bound (H x) (G x)
  unfold S at ht
  omega

lemma near_free (h : Plain H) (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (hm : target q + 2 ≤ marks H) (few : 40*(copies H:ℤ) ≤ q) :
    ∃ G, Comparison q G H ∧ loss H G ≤ 2+4*(copies H:ℤ) := by
  have hq := r.large.base
  have : Nonempty X := Fintype.card_pos_iff.mp (by nlinarith)
  obtain ⟨w⟩ := this
  obtain ⟨K,k,kh,_,ha⟩ := prune_at h w
  obtain ⟨G,g,ex,he⟩ := score_best K k
  have hg : marks G ≤ target q+4 := upper r sz g
  have hb := loss_enlarge kh
  have hc := marks_diff H K
  have hn := dist_nn K G
  have hkg := marks_diff G K
  have ht := loss_tri H K G
  have hgt := loss_tri G K H
  unfold dist at he hn
  have hd : loss H G ≤ 2+4*(copies H:ℤ) := by omega
  refine ⟨G,⟨g,h,ex,by omega,?_⟩,hd⟩
  intro A en x y hy hy'
  obtain ⟨L,l,_,hx,hl⟩ := prune_at h x
  have hh' := charge_absent (g.free.sub en) l.free (show y ∈ L x by rw [hx]; exact hy) hy'
  have := loss_tri A H L
  have := loss_tri A G H
  have := loss_enlarge en
  omega

lemma Tight.cap (a : Tight q 1 G B) (r : Arith q) : marks G ≤ target q + 2 := by
  have hq := r.large.base
  by_contra! hh
  obtain ⟨m,hm⟩ := marks_even a.l.simple
  have he : target q + 4 ≤ marks G := by
    obtain ⟨s,hs⟩ := r.even
    have ht : target q = 2*(s*(q+1)^2) := by unfold target; rw [hs]; ring
    omega
  have ht : deficit q G ≤ 2*q-2 := by
    rw [deficit_eq,a.e.size]
    unfold target at he
    linarith
  have hbar (hs : (Fintype.card (Option X) : ℤ) = q^2+q+1+2)
      (C : Board (Option X) (Option X)) (hc : Free C) (hd : dual C=C) (hr : Regular q C) :
      deficit q G - q + 1 < (#(loops C):ℤ) := by
    have := strong_trace r.sides (by omega) hs C hc hd hr
    omega
  have := (Budget.regular_base ⟨a,ht,by decide⟩ r hbar).1
  omega

/-- Almost no squares forces a polarity host after one deletion, unless
the graph is already free with at most E+1 edges. -/
theorem near_host (h : Plain H) (r : Arith q) (sz : (Fintype.card X:ℤ)=q^2+q+1+1)
    (hm : target q + 2 ≤ marks H) (few : 40*(copies H:ℤ) ≤ q) :
    ((∃ w Q, AwayPlane q w Q ∧ Enlarge (mute H w) Q) ∧
      ∃ x, 2*(#(H x):ℤ) ≤ q+6+4*(copies H:ℤ)) ∨
    (Free H ∧ marks H = target q+2) := by
  have hq := r.large.base
  obtain ⟨G,d,hd⟩ := near_free h r sz hm few
  have g := d.simple
  have hh := d.high
  have nearby {x : X} (hx : 2*(#(G x):ℤ) ≤ q+4) :
      2*(#(H x):ℤ) ≤ q+6+4*(copies H:ℤ) := by
    have := degree_change h g.plain x
    omega
  by_cases dm : ∀ i, q < 10*(#(G i):ℤ)
  · have ht : 20*deficit q G ≤ 41*q := by
      rw [deficit_eq,sz]
      unfold target at hh
      linarith
    have e := initial_bounds g.free g.sym (by omega) (by decide) (by decide) sz (by omega) dm
    have s := sparse_diagonal e r.large g d.ex
    rcases s.dichotomy with ⟨i,w,S,T,a⟩|hp
    · obtain ⟨x,hx⟩ := split_small r sz g hh dm a
      rcases le_total (#T) (#S) with order|order
      · exact Or.inl ⟨⟨w,d.split_case r sz a order⟩,x,nearby hx⟩
      · exact Or.inl ⟨⟨i,d.split_case r sz a.flip order⟩,x,nearby hx⟩
    obtain ⟨B,t⟩ := s.tighten hp
    have en := d.tight_case t
    have := marks_mono en
    have := t.cap r
    exact Or.inr ⟨g.free.sub en,by omega⟩
  · push Not at dm
    obtain ⟨w,hw⟩ := dm
    exact Or.inl ⟨⟨w,d.low_case r sz hw⟩,w,nearby (by omega)⟩


end
end HMY
