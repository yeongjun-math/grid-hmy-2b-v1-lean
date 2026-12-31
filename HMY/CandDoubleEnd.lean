module

public import HMY.CandDouble

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Full
open Removal Lift
open Twin (Wt)
variable {C H Q : Board X X} {s i j k l m u v w x y z a b t : X}
variable {D E F M P V : Wt X} {T S L J B₀ : Finset X}
variable {e : ℤ}
set_option exponentiation.threshold 10000

namespace Double
variable (p : Double q A S T)
include p

lemma high_square : (∑ i ∈ high q A, c q A i)^2 ≤
    1200*q^2*leftover q T := by
  have he := p.norm (f q A)
  rw [← deficit] at he
  have ht : (deficit q A)^2 ≤ 4*q^2 := by
    have hm : 0 ≤ deficit q A := by have := p.low; omega
    have hq := p.pos
    nlinarith only [hm,p.highF,hq]
  have hl : ∑ i, (c q A i)^2 ≤ 12*q*leftover q T := by
    simp_rw [sym_degree p.sym]
    linarith only [he,ht,mul_le_mul_of_nonneg_left p.bound_f.1 p.pos.le,
      mul_le_mul_of_nonneg_left p.delta p.pos.le]
  apply le_trans (cs_on _ _)
  have h := mul_le_mul ((high_count q A).trans p.neg_max) hl (sum_nonneg fun _ _ => sq_nonneg _)
    (show 0 ≤ 100*q by have := p.pos; omega)
  linarith only [h]

theorem spread : q^2 ≤ 10^20 * leftover q T := by
  have he : q*negMass q A ≤ 4*(∑ i ∈ high q A, c q A i) + 700*leftover q T := by
    linarith only [p.negative_sum,p.high_terms,p.neg_max,p.delta,p.pos]
  have hh := p.mass_floor
  rw [gaps_ident,splitMass] at hh
  by_contra! hn
  have ht : q^2 ≤ 10000*(∑ i ∈ high q A, c q A i) := by
    linarith only [he,hh,p.bound_f.2,p.delta,p.pos,hn]
  have hu := (sq_le_sq₀ (sq_nonneg q) ((sq_nonneg q).trans ht)).mpr ht
  linarith only [hu,p.high_square,mul_lt_mul_of_pos_left hn (pow_pos p.pos 2),
    mul_nonneg (sq_nonneg q) (p.pos.le.trans p.delta)]

end Double

end Full

end
end HMY
