module

public import HMY.Reduction

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false

namespace Removal

variable {m w : ℤ}

variable {S : Finset X} {i j u v x y : X}

lemma Phase.at_end (d : Phase q m w) (hn : ¬10^30*(2*w)^12 ≤ q) : m ≤ 10^34 := by
  have := d.wp
  apply le_of_mul_le_mul_right _ (show 0 < w^12 by positivity)
  linarith only [d.upper,hn,show 0 ≤ w^12 by positivity]

lemma last_cost_scalar {s a : ℤ} (d : Phase q m w) (hm : m ≤ 10^34) (hs : 0 ≤ s)
    (hl : s ≤ 10^40*(m*w^6)) (ha : a^2 ≤ s*(2*(s^2+m*w^8*s)+s)) :
    a ≤ 10^79*(m*w^10) := by
  have hw := d.wp
  have hp := d.mpos
  have hh : 1 ≤ m*w^8 := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hw)
  have hu := hl.trans (mul_le_mul_of_nonneg_left
    (d.power (i:=6) (j:=8) (by decide)) (by norm_num))
  have ht : s*(2*(s^2+m*w^8*s)+s) ≤ s^2*(10^41*(m*w^8)) := by
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg s),
      mul_le_mul_of_nonneg_right hh (sq_nonneg s),sq_nonneg s]
  have he := sq_le_sq' (by omega : -(10^40*(m*w^6)) ≤ s) hl
  apply cs_root (by positivity : 0 ≤ 10^79*(m*w^10))
  linarith only [ha,ht,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 10^41*(m*w^8)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (m*w^10)),sq_nonneg (m*w^10)]

lemma Screen.last_cost (a : Screen q h m w G S) (hn : ¬10^30*(2*w)^12 ≤ q) :
    loss G (reduceGraph G S ∅) ≤ 2*10^79*(m*w^10) := by
  have hw := a.scale.wp; have hm := a.scale.mpos
  have hs := internal_bound a.toPlain (by positivity : 0 ≤ m*w^8) a.bounded S
  have ht := last_cost_scalar a.scale (a.scale.at_end hn) (Int.natCast_nonneg _) a.size hs
  have he := reduce_cost G S ∅
  rw [sdiff_empty] at he
  linarith only [he,ht]

lemma step (d : Phase q m w) (b : Room q h G) (hs : w^8 * (#(squares G):ℤ) ≤ q^2) :
    ∃ A, Plain A ∧ Enlarge A G ∧ w*loss G A ≤ 10^86*q ∧
      (Free A ∨ (10^30*(2*w)^12 ≤ q ∧ (2*w)^8 * (#(squares A):ℤ) ≤ q^2)) := by
  obtain ⟨B,J,p,en,hl⟩ := prepare d b hs
  obtain ⟨S,a⟩ := p.screen
  have hw := d.wp; have hm := d.mpos
  have h0 : 0 ≤ m*w^10 := by positivity
  have he := d.power (i:=10) (j:=11) (by decide)
  by_cases hn : 10^30*(2*w)^12 ≤ q
  · obtain ⟨I,i⟩ := a.keep
    refine ⟨reduceGraph B S I,reduce_plain p.toPlain _ _,(reduce_sub _ _ _).trans en,
      d.scaled_cost ?_,Or.inr ⟨hn,i.reduce_bound⟩⟩
    have := loss_tri G B (reduceGraph B S I)
    have := i.reduce_loss
    omega
  · refine ⟨reduceGraph B S ∅,reduce_plain p.toPlain _ _,(reduce_sub _ _ _).trans en,
      d.scaled_cost ?_,Or.inl a.last_free⟩
    have := loss_tri G B (reduceGraph B S ∅)
    have := a.last_cost hn
    omega

def Slack (q h w : ℤ) (G : Board X X) : Prop :=
  Plain G ∧ ∀ B, Plain B → Enlarge B G → w * loss G B ≤ 2*10^86*q → Room q h B

lemma iterate {G : Board X X} {w : ℤ} (hw : 10^150 ≤ w) (hd : 10^30*w^12 ≤ q)
    (b : Slack q h w G) (hs : w^8 * (#(squares G):ℤ) ≤ q^2) :
    ∃ A, Simple A ∧ Enlarge A G ∧ w * loss G A ≤ 2*10^86*q := by
  obtain ⟨m,d⟩ := phase_exists hw hd
  have hq := d.qp
  have hr := b.2 G b.1 (fun _ => Subset.refl _) (by rw [loss_self,mul_zero]; omega)
  obtain ⟨A,g,en,hl,hc⟩ := step d hr hs
  rcases hc with hh|⟨hn,hc⟩
  · exact ⟨A,⟨g.sym,g.diag,hh⟩,en,by omega⟩
  have ba : Slack q h (2*w) A := by
    refine ⟨g,?_⟩
    intro B gb eb hb
    apply b.2 B gb (eb.trans en)
    linarith only [mul_le_mul_of_nonneg_left (loss_tri G A B) (by omega : 0 ≤ w),hl,hb]
  obtain ⟨K,k,ek,hk⟩ := iterate (by omega : 10^150 ≤ 2*w) hn ba hc
  refine ⟨K,k,ek.trans en,?_⟩
  linarith only [mul_le_mul_of_nonneg_left (loss_tri G A K) (by omega : 0 ≤ w),hl,hk]
termination_by q.toNat - w.toNat
decreasing_by
  have h1 : (2*w)^1 ≤ (2*w)^12 := pow_le_pow_right₀ (by omega) (by decide)
  rw [pow_one] at h1
  omega


end Removal

end
end HMY
