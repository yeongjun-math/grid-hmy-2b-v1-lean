module

public import HMY.EvenResidual
public import HMY.TraceGap
public import HMY.Stability
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- All plane arguments in this file need only parity. -/
lemma PlaneData.ofEven (p : Polar q G) (hq : 8 ≤ q) (he : 2 ∣ q) :
    ∃ B, PlaneData q G B := by
  obtain ⟨B,l,hr⟩ := p.matrix
  exact ⟨B,hq,he,p.sz,l,hr⟩

lemma Polar.cap_even (p : Polar q G) (hq : 8 ≤ q) (he : 2 ∣ q) :
    marks G ≤ target q := by
  obtain ⟨_,d⟩ := PlaneData.ofEven p hq he
  have := d.absolute_lower
  have := d.deficit_abs
  omega

lemma Tight.regular_even (d : Tight q 0 G B) (he : 2 ∣ q)
    (ht : 4*deficit q G ≤ 5*q+4) : Regular q B := by
  have hq := d.w.base
  have b : Budget q 0 G B := ⟨d,by omega,le_rfl⟩
  have hz : thin q B = ∅ := by
    by_contra! hh
    obtain ⟨C,hC,hs,hr,hl⟩ := b.augment_one hh
    have p : OneExtra q C := ⟨he,by have := card_new d.e.size; omega,hC,hs,hr⟩
    have := p.loop_bound (by omega)
    omega
  have hn (x : X) : f q B x = 0 := by
    have := d.lo x
    have hh : x ∉ thin q B := by simp [hz]
    rw [mem_thin] at hh
    omega
  exact ⟨hn,by rw [d.e.sym]; exact hn⟩

/-- A self-contained stability input when q is even. -/
theorem even_stability (g : Simple G) (r : Large q) (he : 2 ∣ q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) (hm : 4*(target q - marks G) ≤ q) :
    ∃ Q, Polar q Q ∧ Enlarge G Q := by
  obtain ⟨A,a,ex,hgain⟩ := score_best G g
  have hq := r.base
  have hd := dist_nn G A
  have ha : 4*(target q - marks A) ≤ q := by omega
  have ht : 4*deficit q A ≤ 5*q+4 := by
    rw [deficit_eq,sz]
    unfold target at ha
    linarith
  have dm := min_away a (by omega : 0 < q) sz ha
  have e := initial_bounds a.free a.sym (h:=0) (q:=q) (by omega) (by decide)
    (by decide) (by omega) (by omega) dm
  have s := sparse_diagonal e r a ex
  rcases s.dichotomy with ⟨i,w,S,T,t⟩|h
  · have hl := smaller_iso (t.simple a) (by omega : 0 < q) sz (t.isolated a)
    have hu := t.near_marks a (by omega)
    omega
  obtain ⟨B,hB⟩ := s.tighten h
  have p : Polar q A := ⟨sz,B,hB.l,hB.regular_even he ht⟩
  have hp := p.cap_even (by omega) he
  have := loss_nn G A
  unfold dist at hgain
  exact ⟨A,p,p.recover g (by omega)⟩

theorem even_unique (g : Simple G) (r : Large q) (he : 2 ∣ q)
    (sz : (Fintype.card X:ℤ) = q^2+q+1) (hm : 4*(target q - marks G) ≤ q) :
    ∃! Q, Polar q Q ∧ Enlarge G Q := by
  have hq := r.base
  obtain ⟨Q,p,h⟩ := even_stability g r he sz hm
  have recov {A B : Board X X} (a : Polar q A) (b : Polar q B)
      (ha : Enlarge G A) (hb : Enlarge G B) : Enlarge B A := by
    have ht := loss_tri A G B
    have := marks_diff G A
    have := loss_enlarge ha
    have := loss_enlarge hb
    have := a.cap_even (by omega) he
    exact a.recover b.simple (by omega)
  refine ⟨Q,⟨p,h⟩,?_⟩
  rintro A ⟨a,ha⟩
  funext i
  exact Subset.antisymm (recov p a h ha i) (recov a p ha h i)

end
end HMY
