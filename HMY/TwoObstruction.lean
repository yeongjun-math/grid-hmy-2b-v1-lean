module

public import HMY.FewFar

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


open Removal
variable {t : ℤ}

lemma candidate_of (g : Plain G) (hq : 10^210 ≤ q) (he : 2 ∣ q)
    (sz : (Fintype.card X:ℤ)=q^2+q+1) (hm : marks G = target q + 2*t)
    (hn : 0 ≤ t) (ht : 2*t ≤ q) (hc : (copies G:ℤ) ≤ t*(q-1)) :
    Full.Candidate q G := by
  have hd := def_identity G (show (Fintype.card X:ℤ)=q^2+q+1+0 by omega)
  have hf : deficit q G = q+1-2*t := by omega
  refine ⟨g,hq,he,sz,by omega,by omega,?_,Or.inl ?_⟩
  · rw [full_count g,hf]; linarith only [hc,hq]
  rw [full_count g]
  linarith only [hc,hq,mul_le_mul_of_nonneg_right ht (show 0 ≤ q-1 by omega)]

lemma candidate_with_extra (g : Plain G) (hq : 10^210 ≤ q) (he : 2 ∣ q)
    (sz : (Fintype.card X:ℤ)=q^2+q+1) (hm : marks G = target q + 2*t)
    (hn : 0 ≤ t) (ht : 2*t ≤ q-2) (hc : (copies G:ℤ) ≤ (t+1)*(q-1)) :
    Full.Candidate q G := by
  have hd := def_identity G (show (Fintype.card X:ℤ)=q^2+q+1+0 by omega)
  have hf : deficit q G = q+1-2*t := by omega
  refine ⟨g,hq,he,sz,by omega,by omega,?_,Or.inl ?_⟩
  · rw [full_count g,hf]; linarith only [hc]
  rw [full_count g]
  linarith only [hc,hq,mul_le_mul_of_nonneg_right ht (show 0 ≤ q-1 by omega)]

def few_opposites (G : Board X X) := univ.filter (fun i => errors G i ≤ 1)

/-- At all admissible excesses through q/2, a positive fraction of vertices
belong to at most one quadrilateral. The conclusion is expressed using the
sum of the excess codegrees at each vertex. -/
theorem two_obstruction (g : Plain G) (hq : 10^210 ≤ q) (he : 2 ∣ q)
    (sz : (Fintype.card X:ℤ)=q^2+q+1) (hm : marks G = target q + 2*t)
    (hn : 0 ≤ t) (ht : 2*t ≤ q) (hc : (copies G:ℤ) ≤ t*(q-1)) :
    q^2 < 2*10^200*(#(few_opposites G):ℤ) ∧
      ∀ i ∈ few_opposites G, (∑ j, ((R G i j)^2 + R G i j)) ≤ 2 := by
  have p := candidate_of g hq he sz hm hn ht hc
  constructor
  · have h (i : X) : Lift.slots G i ≤ 2*Lift.ind (few_opposites G) i := by
      unfold Lift.ind
      split
      · have := Full.slots_le G i; omega
      next hn =>
        have h : ¬errors G i ≤ 1 := fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩)
        unfold Lift.slots
        omega
    have hh := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [← Full.short,← mul_sum,Lift.sum_ind] at hh
    linarith only [hh,p.far_two]
  intro i hi
  rw [← p.opposite]
  exact p.sparse_box (by have := (mem_filter.mp hi).2; omega)


end
end HMY
