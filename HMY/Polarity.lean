module

public import HMY.OnePack

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma path_decrease {A B : Board X Y} (he : Enlarge A B) (hB : Free B)
    {i : X} {p : Y} (hn : p ∉ B i) :
    paths B i p ≤ paths A i p + (marks B - marks A) := by
  by_cases hz : ∀ x, B x ⊆ A x
  · have eq : A = B := funext fun i => Subset.antisymm (he i) (hz i)
    simp [eq]
  have hm : ∃ x, ∃ y ∈ B x, y ∉ A x := by
    by_contra! hh
    exact hz (fun x _ => hh x _)
  obtain ⟨x,y,hx,hy⟩ := hm
  have en : Enlarge (addCell A x y) B := by
    intro z w h
    rcases (mem_addCell _ _ _ _ _).mp h with h|⟨h,e⟩
    · exact he z h
    · rwa [h,e]
  have hf := hB.sub en
  have hd : marks (addCell A x y) = marks A + 1 := by
    have hh := deficit_addCell 0 hy
    rw [deficit_eq,deficit_eq] at hh
    omega
  have hl := sum_le_sum (s := univ) (fun z _ => Int.ofNat_le.mpr (card_le_card (en z)))
  change marks (addCell A x y) ≤ marks B at hl
  have hc := path_decrease en hB hn
  have ht := step_paths (show p ∉ addCell A x y i from fun h => hn (en i h)) hf
  omega
termination_by (marks B - marks A).toNat
decreasing_by omega

def commonBoard (A B : Board X X) := fun i => A i ∩ B i

lemma common_loss (A B : Board X X) :
    marks A - marks (commonBoard A B) = loss A B := by
  have ht : sheet (commonBoard A B) = sheet A ∩ sheet B := by
    ext z
    simp [commonBoard]
  rw [← sheet_card,← sheet_card,ht]
  unfold loss
  have := card_sdiff_add_card_inter (sheet A) (sheet B)
  omega

lemma charge_absent (hf : Free G) (hb : Free B) {i p : X} (hp : p ∈ B i) (hn : p ∉ G i) :
    paths G i p ≤ loss G B := by
  have en : Enlarge (commonBoard G B) G := fun _ => inter_subset_left
  have em : Enlarge (commonBoard G B) B := fun _ => inter_subset_right
  have he := path_decrease en hf hn
  rw [safe_of_enlarge em hb (fun h => hn (en _ h)) hp,common_loss,zero_add] at he
  exact he

lemma abs_min (hs : dual B = B) (hb : Free B) (hr : Regular q B)
    (sz : (Fintype.card X : ℤ) = q^2+q+1) (he : 2 ∣ q) (i : X) : 1 ≤ loopNbr B i := by
  by_contra! hn
  have hz : loopNbr B i = 0 := by omega
  have hi : i ∉ B i := fun h => zero_loop_nbr hz h h
  obtain ⟨m,hm⟩ := degree_even_on hs (B i) (fun _ h => zero_loop_nbr hz h)
  have he₁ := regular_miss hb hr (h := 0) (by omega) i
  have he₂ := card_le_card (inter_subset_left (s₁ := miss B i) (s₂ := B i))
  have ht := sum_miss hb i (B i)
  rw [← sum_meet,hm,ite_eq_right hi] at ht
  have hd := hr.1 i
  unfold f at hd
  obtain ⟨k,hk⟩ := he
  omega

lemma abs_number (hs : dual B = B) (hb : Free B) (hr : Regular q B)
    (sz : (Fintype.card X : ℤ) = q^2+q+1) (he : 2 ∣ q) (hq : 0 ≤ q) :
    q+1 ≤ (#(loops B) : ℤ) := by
  have ht := isum_lo (s := univ) (a := 1) (w := fun i => (loopNbr B i : ℤ))
    (fun i _ => by exact_mod_cast abs_min hs hb hr sz he i)
  rw [loop_total hr,card_univ,sz] at ht
  by_contra! hn
  have hf : (#(loops B) : ℤ) ≤ q := by omega
  linarith only [ht,mul_le_mul_of_nonneg_left hf (by omega : 0 ≤ q+1)]

def target (q : ℤ) := q*(q+1)^2

/-- The graph below a regular symmetric incidence matrix of a plane. -/
structure Polar (q : ℤ) (G : Board X X) : Prop where
  sz : (Fintype.card X : ℤ) = q^2+q+1
  matrix : ∃ B, Looped G B ∧ Regular q B

namespace Polar
variable (p : Polar q G)
include p
lemma simple : Simple G := by
  obtain ⟨B,l,_⟩ := p.matrix
  exact l.simple

lemma cap (r : Arith q) : marks G ≤ target q := by
  obtain ⟨B,l,hr⟩ := p.matrix
  have ha := abs_number l.sym l.free hr p.sz r.even (by have := r.large.base; omega)
  have hd : deficit q B = 0 := sum_eq_zero (fun i _ => hr.1 i)
  rw [deficit_eq,l.loop_sum,p.sz] at hd
  unfold target
  linarith

lemma min_deg (i : X) : q ≤ (#(G i) : ℤ) := by
  obtain ⟨B,l,hr⟩ := p.matrix
  have ht : B i ⊆ insert i (G i) := by
    intro x hx
    by_cases he : x = i
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (l.off hx he)
  have := card_le_card ht
  have := card_insert_le i (G i)
  have hh := hr.1 i
  unfold f at hh
  omega

lemma diameter {i j : X} (hne : i ≠ j) (hn : j ∉ G i) : (G i ∩ G j).Nonempty := by
  obtain ⟨B,l,hr⟩ := p.matrix
  have he := regular_miss l.free hr (h := 0) (by have := p.sz; omega) i
  have hm : (B i ∩ B j).Nonempty := by
    by_contra! hh
    have hj : j ∈ miss B i := mem_miss.mpr ⟨hne.symm,hh⟩
    have := card_pos.mpr (show (miss B i).Nonempty from ⟨j,hj⟩)
    omega
  obtain ⟨x,hx⟩ := hm
  obtain ⟨hi,hj⟩ := mem_inter.mp hx
  have h0 : j ∉ B i := fun h => hn (l.off h hne.symm)
  have h1 : x ≠ j := fun e => h0 (e ▸ hi)
  have h2 : x ≠ i := fun e => h0 ((sym_mem l.sym).mp (e ▸ hj))
  exact ⟨x,mem_inter.mpr ⟨l.off hi h2,l.off hj h1⟩⟩

lemma rich {i j : X} (hne : i ≠ j) (hn : j ∉ G i) : q-1 ≤ paths G i j := by
  have g := p.simple
  have hi := p.min_deg j
  have hh : (#(miss G i ∩ G j) : ℤ) ≤ 1 := by
    have hs : miss G i ∩ G j ⊆ G i ∩ G j := by
      intro z hz
      obtain ⟨hm,hz⟩ := mem_inter.mp hz
      obtain ⟨hne,he⟩ := mem_miss.mp hm
      refine mem_inter.mpr ⟨?_,hz⟩
      by_contra he'
      exact (ne_empty_iff_nonempty.mpr (p.diameter hne.symm he')) he
    exact_mod_cast (card_le_card hs).trans (g.free i j hne)
  rw [paths_eq g.free hn,g.sym,sym_r g.sym]
  omega

lemma recover (hB : Simple B) (hc : loss G B < q-1) : Enlarge B G := by
  intro i j hj
  by_contra hn
  by_cases he : i = j
  · subst j; exact hB.diag i hj
  exact (not_lt_of_ge ((p.rich he hn).trans (charge_absent p.simple.free hB.free hj hn))) hc
end Polar


end
end HMY
