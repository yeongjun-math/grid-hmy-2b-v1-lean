module

public import HMY.Residues

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- Simple graph, authorized extra diagonal, and the uniform estimates obtained together. -/
structure Sparse (q h : ℤ) (G B : Board X X) : Prop where
  e : Bounds q h B
  w : Large q
  l : Looped G B
  ex : Exchange G
  few : ∀ i, 10^18 * J q B i ≤ q

lemma light_bounds (g : Simple G) (e : Bounds q h G) : Bounds q h (diagonal G (light q G)) := by
  have l := light_looped g e
  let T := light q G
  let A := diagonal G T
  have hp (i : X) : posW q A i ≤ posW q G i := by
    unfold posW A
    rw [f_diagonal g]
    split <;> omega
  have hn (i : X) : negW q A i = negW q G i := by
    unfold negW A
    rw [f_diagonal g]
    split
    next h => have := (mem_light.mp h).1; omega
    next => omega
  refine ⟨e.large,e.bot,e.top,e.size,l.free,l.sym,?_,?_,?_,?_⟩
  · intro i
    have he := hp i
    have := e.pos i
    change 1000*posW q A i ≤ 901*q
    omega
  · intro i
    rw [f_diagonal g]
    split
    next h => have := (mem_light.mp h).1; omega
    next => simpa using e.neg i
  · have he : plusMass q A ≤ plusMass q G := sum_le_sum fun i _ => hp i
    have := e.P
    change 100*plusMass q A ≤ 301*q
    omega
  · have he : negMass q A = negMass q G := sum_congr rfl (fun i _ => hn i)
    change negMass q A ≤ 98
    exact he.le.trans e.H

theorem sparse_diagonal (e : Bounds q h G) (w : Large q) (g : Simple G) (ex : Exchange G) :
    Sparse q h G (diagonal G (light q G)) := by
  have l := light_looped g e
  refine ⟨light_bounds g e,w,l,ex,?_⟩
  intro i
  have he : diagonal G (light q G) i ∩ thin q (diagonal G (light q G)) ⊆
      G i ∩ (thin q G \ light q G) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    rw [mem_thin,f_diagonal g] at h2
    have hn : x ∉ light q G := by
      intro hh
      rw [ite_eq_left hh,(mem_light.mp hh).1] at h2
      omega
    rw [ite_eq_right hn,sub_zero] at h2
    have ho := (mem_diagonal.mp h1).resolve_right (fun h => hn (h.1.symm ▸ h.2))
    exact mem_inter.mpr ⟨ho,mem_sdiff.mpr ⟨mem_thin.mpr h2,hn⟩⟩
  rw [sym_J l.sym]
  have := card_le_card he
  have := few_dark e w g ex i
  omega

namespace Sparse
variable (a : Sparse q h G B)
include a

lemma good_cheap (i : X) : ∃ x ∈ B i, f q B x = 0 ∧
    (#(miss B x) : ℤ) ≤ posW q B i + 50 := by
  obtain ⟨m,_,hm,ht⟩ := a.e.good_size i (posW q B i + 50)
  rw [add_sub_cancel_left] at hm
  have := a.w.base
  have := a.e.P
  have := a.e.card_lo i
  have := a.few i
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(good q B i (posW q B i + 50)) by omega)
  exact ⟨x,mem_good.mp hx⟩

lemma good_many (i : X) {b : ℤ} (hb : 95*q ≤ 100*b) :
    10^17 * ((#(B i) : ℤ) - #(good q B i b)) ≤ q := by
  obtain ⟨m,hm,hm',ht⟩ := a.e.good_size i b
  have hq := a.w.base
  have hp := a.e.P
  have hx := a.e.pos i
  have hf := a.few i
  have hv : 4*q ≤ 100*(b-posW q B i) := by omega
  have ht' : m ≤ 80 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*q by omega)
    linarith only [mul_le_mul_of_nonneg_left hv hm,hm',hp,hq]
  omega

lemma local_change {i : X} {E P : Finset X} (hi : i ∉ P) (ho : ∀ p ∈ P, p ∉ B i)
    (hp : ∀ p ∈ P, ∀ x ∈ P, p ≠ x → B p ∩ B x = ∅)
    (hx : ∀ p ∈ P, ∀ x ∈ B i, x ∉ E → ∀ y, x ∈ B y → p ∈ B y → False) :
    (#P : ℤ) ≤ 101*(#E : ℤ) := by
  apply star_exchange a.l.simple a.ex a.l.en hi (fun p h h' => ho p h (a.l.en i h')) hp
  intro p h x hh he
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hp,hx'⟩ := mem_inter.mp hy
  exact hx p h x (a.l.en _ hh) he y ((sym_mem a.e.sym).mp hx') ((sym_mem a.e.sym).mp hp)

end Sparse


end
end HMY
