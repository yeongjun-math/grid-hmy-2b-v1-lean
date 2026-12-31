module

public import HMY.Price

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

variable {H Q L K : Board X X} {i j k l x y z u v : X}

/-- Added edges are disjoint in pairs and lie in the specified set. -/
structure MatchOn (H G : Board X X) (S : Finset X) : Prop where
  en : Enlarge G H
  ends : ∀ i j, j ∈ H i → j ∉ G i → i ∈ S ∧ j ∈ S
  once : ∀ i, #(H i \ G i) ≤ 1

lemma Paid.matching {t : ℤ} (p : PlaneData q Q B) (h : Plain H)
    (a : Paid q (target q) t H Q) : MatchOn H Q (loops B) := by
  have ab (i j : X) (hj : j ∈ H i) (hn : j ∉ Q i) : i ∈ loops B ∧ j ∈ loops B :=
    p.equality_paths (h.ne hj).symm hn (a.price _ _ hj hn)
  refine ⟨a.en,ab,?_⟩
  obtain ⟨z,hz⟩ := p.nucleus a.full
  intro i
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  obtain ⟨hi,h1⟩ := ab _ _ hj hj'
  have h2 := (ab _ _ hk hk').2
  rw [← hz] at hi h1 h2
  by_contra hn
  have hh : around H j i k z :=
    ⟨h.flip hj,hk,h.flip (a.en _ h2),a.en _ h1,hn,p.l.simple.ne hi⟩
  have he := extra_two (A:=Q) hh (fun e => hj' (p.l.simple.flip e)) hk'
  rw [a.none] at he
  exact notMem_empty _ he

namespace MatchOn
variable {S : Finset X} (b : MatchOn H G S)
include b

lemma unique (h1 : x ∈ H i) (h2 : x ∉ G i) (hy : y ∈ H i) (hn : y ≠ x) : y ∈ G i := by
  by_contra he
  exact hn (card_le_one.mp (b.once i) _ (mem_sdiff.mpr ⟨hy,he⟩) _ (mem_sdiff.mpr ⟨h1,h2⟩))

lemma isolated_arc (g : Simple G) (h : Plain H) (ind : ∀ x ∈ S, ∀ y ∈ G x, y ∉ S)
    (hc : around H i j k l) (hn : j ∉ G i) : singleArc G (i,j,k,l) := by
  obtain ⟨h1,h2,h3,h4,he,hf⟩ := hc
  have hk := b.unique (h.flip h1) (fun h => hn (g.flip h)) h2 he.symm
  have hl := b.unique h1 hn (h.flip h4) hf.symm
  have hh : l ∈ G k := by
    by_contra hh
    exact ind j (b.ends i j h1 hn).2 k hk (b.ends k l h3 hh).1
  exact ⟨hn,hk,hh,g.flip hl⟩

lemma no_extra (g : Simple G) (h : Plain H) (ind : ∀ x ∈ S, ∀ y ∈ G x, y ∉ S) :
    extraSquares H G = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j,k,l⟩ hh
  obtain ⟨hh,h0,h1,h2,h3,h4⟩ := mem_filter.mp hh
  have ht := in_squares.mp hh
  apply h0
  exact in_squares.mpr ⟨by_contra fun hn => h1 (b.isolated_arc g h ind ht hn),
    by_contra fun hn => h2 (b.isolated_arc g h ind ht.turn hn),
    by_contra fun hn => h3 (b.isolated_arc g h ind ht.turn.turn hn),
    by_contra fun hn => h4 (b.isolated_arc g h ind ht.turn.turn.turn hn),
    ht.2.2.2.2.1,ht.2.2.2.2.2⟩

lemma tariff (g : Simple G) (h : Plain H) {t r : ℤ} (he : marks H - marks G = 2*t)
    (ind : ∀ x ∈ S, ∀ y ∈ G x, y ∉ S)
    (price : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → paths G x y = r) :
    (copies H:ℤ) = t*r := by
  have hh (z : X × X) (hz : z ∈ sheet H \ sheet G) : paths G z.1 z.2 = r := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    have hj := mem_sheet.mp h1
    obtain ⟨a,b'⟩ := b.ends _ _ hj (fun h => h2 (mem_sheet.mpr h))
    exact price _ a _ b' (h.ne hj).symm
  have hd : loss H G = 2*t := by rw [marks_diff,loss_enlarge b.en,sub_zero] at he; exact he
  have ht : pathBill H G = 2*t*r := by
    rw [pathBill,sum_congr rfl hh,sum_const,nsmul_eq_mul,← loss,hd]
  have hc := count_by_added h g.plain b.en
  rw [b.no_extra g h ind,card_empty,ht,(copies_free g.plain).mpr g.free] at hc
  push_cast at hc
  linarith only [hc]
end MatchOn

theorem count_abs_matching (p : PlaneData q Q B) (h : Plain H)
    {t : ℤ} (he : marks H - marks Q = 2*t)
    (b : MatchOn H Q (loops B)) : (copies H:ℤ) = t*(q-1) :=
  b.tariff p.l.simple h he (fun _ hx _ hy => p.l.none_absolute hx hy)
    (fun _ hx _ hy hne => p.both_absolute hne hx hy)


end
end HMY
