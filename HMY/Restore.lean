module

public import HMY.Tolls
public import HMY.Merge
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {Q : Board X X} {T : Finset X} {x y z : X} {s : ℤ}

def relink (A : Board X X) (x y : X) := starOn A x {y}

@[simp] lemma mem_relink :
    z ∈ relink A x y i ↔ z ∈ A i ∨ (i=x ∧ z=y) ∨ (i=y ∧ z=x) := by
  simp [relink,mem_starOn,and_comm]

lemma relink_en (A : Board X X) (x y : X) : Enlarge A (relink A x y) :=
  fun _ _ h => mem_relink.mpr (Or.inl h)

lemma relink_sub (g : Simple Q) (en : Enlarge A Q) (hy : y ∈ Q x) :
    Enlarge (relink A x y) Q := by
  intro i p h
  rcases mem_relink.mp h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact en _ h
  · exact hy
  · exact g.flip hy

lemma relink_simple (g : Simple Q) (a : Simple A) (en : Enlarge A Q) (hy : y ∈ Q x) :
    Simple (relink A x y) := by
  have hh := relink_sub g en hy
  refine ⟨sym_of_mem ?_,fun i h => g.diag _ (hh i h),g.free.sub hh⟩
  intro i j h
  rw [mem_relink] at h ⊢
  exact h.imp (fun he => a.flip he) (fun u => u.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm))

lemma relink_count (a : Simple A) (hne : x ≠ y) (hn : y ∉ A x) :
    marks (relink A x y) = marks A + 2 := by
  have he : sheet (relink A x y) \ sheet A = {(x,y),(y,x)} := by
    ext ⟨i,j⟩
    have hx : x ∉ A y := fun h => hn (a.flip h)
    simp only [mem_sdiff,mem_sheet,mem_relink,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  have ht := marks_diff (relink A x y) A
  rw [loss_enlarge (relink_en _ _ _),loss,he,card_insert_of_notMem (by simp [hne]),card_singleton] at ht
  omega

lemma relink_value (a : Simple A) (hne : x ≠ y) (hn : y ∉ A x) (hx : x ∈ T) (hy : y ∈ T) :
    toll (relink A x y) T = toll A T + 2*(touch A T x + touch A T y) := by
  have he (i : X) (_ : i ∈ univ) :
      pairs (touch (relink A x y) T i) =
        pairs (touch A T i) + (if i=x then 2*touch A T x else 0) +
        (if i=y then 2*touch A T y else 0) := by
    by_cases hix : i=x
    · subst i
      have hi : relink A x y x ∩ T = insert y (A x ∩ T) := by
        ext j
        simp only [mem_inter,mem_insert,mem_relink]
        grind
      rw [ite_eq_left rfl,ite_eq_right hne,touch,hi,
        card_insert_of_notMem (fun h => hn (mem_inter.mp h).1),Nat.cast_add,Nat.cast_one,touch,pairs,pairs]
      ring
    by_cases hiy : i=y
    · subst i
      have hi : relink A x y y ∩ T = insert x (A y ∩ T) := by
        ext j
        simp only [mem_inter,mem_insert,mem_relink]
        grind
      rw [ite_eq_left rfl,ite_eq_right hne.symm,touch,hi,
        card_insert_of_notMem (fun h => hn (a.flip (mem_inter.mp h).1)),Nat.cast_add,Nat.cast_one,
        touch,pairs,pairs]
      ring
    have hi : relink A x y i = A i := by ext; simp [hix,hiy]
    simp [touch,hi,hix,hiy]
  rw [toll,sum_congr rfl he,sum_add_distrib,sum_add_distrib,← toll,sum_ite_eq',sum_ite_eq',
    ite_eq_left (mem_univ _),ite_eq_left (mem_univ _)]
  ring

lemma relink_erase (A : Board X X) (x : X) (hy : y ∉ T) :
    toll (relink A x y) (T.erase x) ≤ toll A T := by
  apply toll_le
  intro i
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,h'⟩ := mem_inter.mp hj
  obtain ⟨hne,ht⟩ := mem_erase.mp h'
  exact mem_inter.mpr ⟨(mem_relink.mp hj).resolve_right
    (fun h => h.elim (fun hh => hy (hh.2 ▸ ht)) (fun hh => hne hh.2)),ht⟩

structure Attachment (Q A : Board X X) (T : Finset X) (s : ℤ) : Prop where
  g : Simple Q
  a : Simple A
  en : Enlarge A Q
  balance : marks Q - marks A = 2*((#T:ℤ)-s)

def ClosedIn (Q A : Board X X) (T : Finset X) :=
  ∀ ⦃x y⦄, y ∈ Q x → y ∉ A x → x ∈ T

lemma ClosedIn.both (he : ClosedIn Q A T) (g : Simple Q) (a : Simple A)
    (hy : y ∈ Q x) (hn : y ∉ A x) : x ∈ T ∧ y ∈ T :=
  ⟨he hy hn,he (g.flip hy) (fun h => hn (a.flip h))⟩

/-- It suffices to consider missing edges internal to T such that restoring
each would increase the prescribed lower bound by less than its actual cost. -/
theorem attachment_induction {Q : Board X X} {F : ℤ → ℤ} {c k : ℤ} (hc : 0 ≤ c)
    (rise : ∀ r, k ≤ r → F r ≤ F (r+1))
    (arg : ∀ A T s, Attachment Q A T s → k ≤ s → ClosedIn Q A T →
      (∀ x y, y ∈ Q x → y ∉ A x →
        F (s+1)-F s < 2*c*(touch A T x + touch A T y)) → F s ≤ c*toll A T)
    {A : Board X X} {T : Finset X} {s : ℤ} (u : Attachment Q A T s) (hk : k ≤ s) :
    F s ≤ c*toll A T := by
  by_contra! h
  have recover (x y : X) (hy : y ∈ Q x) (hn : y ∉ A x)
      (S : Finset X) (r : ℤ) (hr : k ≤ r) (he : (#S:ℤ)-r = (#T:ℤ)-s-1) :
      F r ≤ c*toll (relink A x y) S := by
    have en := relink_sub u.g u.en hy
    have he' := relink_count u.a (u.g.ne hy).symm hn
    have hv : Attachment Q (relink A x y) S r :=
      ⟨u.g,relink_simple u.g u.a u.en hy,en,by have := u.balance; omega⟩
    have := marks_mono en
    exact attachment_induction hc rise arg hv hr
  have hclosed : ClosedIn Q A T := by
    intro y x hx hn
    by_contra hy
    have hx' := u.g.flip hx
    have hn' : y ∉ A x := fun h => hn (u.a.flip h)
    have hu := mul_le_mul_of_nonneg_left (relink_erase A x hy) hc
    by_cases ht : x ∈ T
    · have hh := recover x y hx' hn' (T.erase x) s hk (by have := card_erase_add_one ht; omega)
      omega
    · have hh := recover x y hx' hn' (T.erase x) (s+1) (by omega)
        (by rw [erase_eq_of_notMem ht]; omega)
      have := rise s hk
      omega
  apply (not_le.mpr h)
  apply arg A T s u hk hclosed
  intro x y hy hn
  obtain ⟨hx,ht⟩ := hclosed.both u.g u.a hy hn
  have hr := recover x y hy hn T (s+1) (by omega) (by omega)
  rw [relink_value u.a (u.g.ne hy).symm hn hx ht] at hr
  linarith
termination_by (marks Q - marks A).toNat
decreasing_by omega


end
end HMY
