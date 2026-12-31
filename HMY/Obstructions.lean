module

public import HMY.Typical

@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


def medium (q : ℤ) (B : Board X X) :=
  univ.filter fun p => 10^21 < f q B p ∧ p ∉ heavy q 16 B

def usable (q : ℤ) (B : Board X X) (v : X) :=
  (typical q B v).filter fun i => potential q B i ∩ medium q B = ∅

def remote (q : ℤ) (B : Board X X) (v : X) :=
  (usable q B v).filter fun i => ∃ p ∈ potential q B i, p ∉ special q B ∧ p ≠ i

def triangular (q : ℤ) (B : Board X X) (v : X) :=
  (usable q B v).filter fun i =>
    i ∈ potential q B i ∧ i ∉ special q B ∧ ¬ B i ⊆ miss B i

lemma joint_choice {s : Finset X} (P : X → X → Prop) (hs : ∀ i ∈ s, ∃ x, P i x) :
    ∃ z : X → X, ∀ i ∈ s, P i (z i) := by
  classical
  have h (i : X) : ∃ x, i ∈ s → P i x := by
    by_cases hi : i ∈ s
    · obtain ⟨x,hx⟩ := hs i hi
      exact ⟨x,fun _ => hx⟩
    · exact ⟨i,fun hh => False.elim (hi hh)⟩
  choose z hz using h
  exact ⟨z,hz⟩

lemma usable_loss (e : Bounds q h B) (w : Large q) (v : X) :
    10^21*((#(typical q B v) : ℤ) - #(usable q B v)) ≤ 4*q := by
  let t := typical q B v \ usable q B v
  have hp (i : X) (hi : i ∈ t) : ∃ p, p ∈ potential q B i ∩ medium q B := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact ne_empty_iff_nonempty.mp (fun he => h2 (mem_filter.mpr ⟨h1,he⟩))
  obtain ⟨z,hz⟩ := joint_choice _ hp
  have ht (i : X) (hi : i ∈ t) : Typical q B v i := as_typical e.sym (mem_sdiff.mp hi).1
  have hco := card_via (s := t) (t := medium q B) (z := z) (by
    intro i hi j hj he
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp (hz i hi)
    have h₃ := (mem_inter.mp (hz j hj)).1
    rw [← he] at h₃
    exact (mem_filter.mp h₂).2.2 ((ht i hi).shared (ht j hj) e w hn h₁ h₃))
    (fun i hi => (mem_inter.mp (hz i hi)).2)
  have hd : (#(medium q B) : ℤ)*(10^21) ≤ plusMass q B := by
    apply cost_of_set (pos_nn q B)
    intro i hi
    have := (mem_filter.mp hi).2.1
    unfold posW
    omega
  have := e.P
  have := w.base
  have ha : (#(typical q B v) : ℤ) ≤ (#t : ℤ) + #(usable q B v) := cut_bound _ _
  omega

lemma outside_special {p : X} (hp : p ∉ special q B) :
    0 ≤ f q B p ∧ p ∉ heavy q 16 B ∧ p ∉ tall q B ∧ 10^24*J q B p < q := by
  simp only [special,mem_union,not_or,mem_high,manyJ,mem_filter,mem_univ,true_and,not_lt,not_le] at hp
  exact ⟨hp.1.1.1,hp.1.1.2,hp.1.2,hp.2⟩

lemma usable_small (e : Bounds q h B) (w : Large q) {v i p : X}
    (hi : i ∈ usable q B v) (hp : p ∈ potential q B i) (ho : p ∉ special q B) :
    1 ≤ f q B p ∧ f q B p ≤ 10^21 := by
  have t := as_typical e.sym (mem_filter.mp hi).1
  obtain ⟨hf,hn,ht,_⟩ := outside_special ho
  constructor
  · have h0 : f q B p ≠ 0 := fun h => ht (t.full_tall e w hp h)
    omega
  · by_contra! hh
    exact disj_at (mem_filter.mp hi).2 hp (mem_filter.mpr ⟨mem_univ _,hh,hn⟩)

lemma confine (e : Bounds q h B) (w : Large q) {v i p x y : X}
    (hi : i ∈ usable q B v) (hp : p ∈ potential q B i) (ho : p ∉ special q B)
    (hix : x ∈ B i) (hxy : x ∈ B y) (hyp : p ∈ B y) :
    x ∈ inside q B v ∧ y ∈ inside q B v := by
  have t := as_typical e.sym (mem_filter.mp hi).1
  obtain ⟨hf,hk⟩ := usable_small e w hi hp ho
  have hj := (outside_special ho).2.2.2
  have hq := w.base
  have hh := mem_potential.mp hp
  have hn := fullR_blank (show 0 < fullR q B i p by omega)
  obtain ⟨h1,h2,_⟩ := t.force e w hp
  have h3 := deg_f q B p
  constructor
  · by_contra hx
    obtain ⟨hnv,hc,_⟩ := outside hx
    have hl := sees_two q hix t.inc hnv
    have hu : posW q B x ≤ 10^21 := by have := t.small; omega
    have hu' : f q B x ≤ 10^21 := (le_max_left _ _).trans hu
    have hb := e.cancel hn hix hxy hyp
    have hb' := mul_le_mul hu' hk (by omega : 0 ≤ f q B p) (by decide : 0 ≤ (10:ℤ)^21)
    have hb'' := mul_le_mul_of_nonneg_right
      (show posW q B x + 1 ≤ 10^21+1 by omega) (J_nn q B p)
    omega
  · by_contra hy
    obtain ⟨_,hc,hα⟩ := outside hy
    have hni : i ∉ B p := fun h => hn ((sym_mem e.sym).mp h)
    have hb := e.cancel hni ((sym_mem e.sym).mp hyp)
      ((sym_mem e.sym).mp hxy) ((sym_mem e.sym).mp hix)
    have hb' : f q B y * f q B i ≤ posW q B y * 10^21 :=
      mul_le_mul (le_max_left _ _) t.cap (by have := t.low; omega) (pos_nn _ _ _)
    have hb'' := mul_le_mul_of_nonneg_left (t.few e.sym)
      (show 0 ≤ posW q B y + 1 by have := pos_nn q B y; omega)
    omega

lemma remote_bd (e : Bounds q h G) (w : Large q) (g : Simple G) (ex : Exchange G) (v : X) :
    #(remote q G v) < loopRam := by
  obtain ⟨z,hz⟩ := joint_choice
    (s := remote q G v) (fun i p => p ∈ potential q G i ∧ p ∉ special q G ∧ p ≠ i)
    (fun _ hi => (mem_filter.mp hi).2)
  have ht (i : X) (hi : i ∈ remote q G v) :=
    as_typical e.sym (mem_filter.mp (mem_filter.mp hi).1).1
  have hu (i : X) (hi : i ∈ remote q G v) := (mem_filter.mp hi).1
  apply blocked g ex (s := remote q G v) (H := inside q G v) (z := z)
  · intro i hi j hj he
    by_contra hn
    have h' := (hz j hj).1
    rw [← he] at h'
    exact (outside_special (hz i hi).2.1).2.1 ((ht i hi).shared (ht j hj) e w hn (hz i hi).1 h')
  · exact fun _ hi => (hz _ hi).2.2
  · intro i hi
    have := w.base
    have := mem_potential.mp (hz i hi).1
    exact fullR_blank (q := q) (by omega)
  · exact fun i hi _ _ => confine e w (hu i hi) (hz i hi).1 (hz i hi).2.1
  · have hh := inside_bd e v
    change 101*(#(inside q G v) : ℤ)^2 < ((10^56 : ℕ) : ℤ)
    rw [Nat.cast_pow, show ((10:ℕ):ℤ) = 10 by decide]
    nlinarith [show (#(inside q G v) : ℤ) ≤ 10^26 by omega]

lemma triangular_bd (e : Bounds q h G) (w : Large q) (g : Simple G) (v : X) :
    (#(triangular q G v) : ℤ) ≤ 10^52 := by
  have he : (#(triangular q G v) : ℤ) ≤ (#(inside q G v) : ℤ)^2 := by
    apply multihit g.free
    intro i hi
    obtain ⟨hi,hp,ho,hn⟩ := mem_filter.mp hi
    obtain ⟨x,y,ha,hb,hc,hd⟩ := triangle_missed g hn
    obtain ⟨hx,hy⟩ := confine e w hi hp ho ha hb hc
    exact ⟨x,ha,y,g.flip hc,hx,hy,hd⟩
  have hh := inside_bd e v
  nlinarith [show (#(inside q G v) : ℤ) ≤ 10^26 by omega]


end
end HMY
