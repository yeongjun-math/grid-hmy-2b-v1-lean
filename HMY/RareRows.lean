module

public import HMY.Prepare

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

def clip (q w : ℤ) (G : Board X X) (x : X) := min (posW q G x) (w^6+1)
def off (q : ℤ) (G : Board X X) (J : Finset X) (x : X) :=
  if x ∈ J then 0 else posW q G x
def tall (q : ℤ) (G : Board X X) (p : X → ℤ) :=
  univ.filter fun i => q ≤ 10^14*load G p i

structure Clear (q w : ℤ) (G : Board X X) (i : X) : Prop where
  small : |f q G i| ≤ w^6
  er : 10^14 * errors G i ≤ q
  clipped : 10^14 * load G (clip q w G) i ≤ q
  room : 10^12 * cp q G i ≤ (10^12-1)*q

lemma lower_spread {p : X → ℤ} (hp : ∀ x, 0 ≤ p x)
    (hm : ∀ x, 2*10^14*p x ≤ q) (hq : 0 ≤ q) (i : X) (hi : i ∈ tall q G p) :
    q^2 ≤ 2*10^28*spread G p i := by
  have ht := (mem_filter.mp hi).2
  change q ≤ 10^14*load G p i at ht
  have he (x : X) (_ : x ∈ G i) : 2*10^14*(p x)^2 ≤ q * p x := by
    linarith only [mul_le_mul_of_nonneg_right (hm x) (hp x)]
  have hs := sum_le_sum he
  rw [← mul_sum,← mul_sum] at hs
  change 2*10^14 * load G (fun x => (p x)^2) i ≤ q * load G p i at hs
  rw [spread]
  have hn : 0 ≤ load G p i := sum_nonneg fun x _ => hp x
  linarith only [hs,mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_right ht hq]

lemma Phase.budget (d : Phase q m w) :
    (10000*q)^2+(m*w^8)*(2*(m*w^10)*(10000*q)) ≤
      10^9*(m*w^6)*q^2 := by
  have hw := d.wp
  have hm := d.mpos
  have hq := d.qp
  have he : 1 ≤ m*w^6 := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hw)
  linarith only [mul_le_mul_of_nonneg_right d.upper (by positivity : 0 ≤ m*w^6*q),
    mul_le_mul_of_nonneg_right he (sq_nonneg q),sq_nonneg q]

namespace Prepared
variable {J : Finset X} (a : Prepared q h m w G J)
include a

lemma tall_bound {p : X → ℤ} (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, p x ≤ posW q G x)
    (hv : ∀ x, p x ≤ 2*(m*w^10)) :
    (#(tall q G p):ℤ) ≤ 10^38*(m*w^6) := by
  have d := a.scale
  have hw := d.wp
  have hm := d.mpos
  have hq := d.qp
  have ht (x : X) : 2*10^14*p x ≤ q := by
    have := d.small (i:=10) (by decide); have := hv x; omega
  have he : ∑ x, p x ≤ 10000*q := (sum_le_sum fun i _ => hu i).trans a.toDense.positive
  have hn : 0 ≤ ∑ x, p x := sum_nonneg fun i _ => hp i
  have hs : ∑ x, (p x)^2 ≤ 2*(m*w^10)*(10000*q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(m*w^10)))
    rw [mul_sum]
    exact sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hv x) (hp x)
  have ht' := norm_spread a.toPlain hp (by positivity : 0 ≤ m*w^8) a.bounded
  have hr := ht'.trans (add_le_add (sq_le_sq' (by omega) he)
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m*w^8)))
  have hk := cost_of_set (fun i => mul_nonneg (by norm_num : (0:ℤ) ≤ 2*10^28)
    (spread_nn hp G i)) (lower_spread hp ht (le_of_lt hq) (G:=G))
  rw [← mul_sum] at hk
  apply le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
  linarith only [hk,hr.trans d.budget,sum_nonneg (s:=univ) (fun i _ => spread_nn hp G i)]

lemma cap_clip : (#(tall q G (clip q w G)):ℤ) ≤ 10^38*(m*w^6) := by
  have hw := a.scale.wp
  have hm := a.scale.mpos
  apply a.tall_bound
  · intro x; exact le_min (pos_nn _ _ _) (by positivity)
  · intro x; exact min_le_left _ _
  · intro x
    apply (min_le_right _ _).trans
    have hi : w^6 ≤ m*w^6 := by
      simpa using mul_le_mul_of_nonneg_right hm (show 0 ≤ w^6 by positivity)
    have hl : 1 ≤ w^6 := one_le_pow₀ hw
    have := a.scale.power (i:=6) (j:=10) (by decide)
    omega

lemma cap_off : (#(tall q G (off q G J)):ℤ) ≤ 10^38*(m*w^6) := by
  have := a.scale.wp; have := a.scale.mpos
  apply a.tall_bound
  · intro x; unfold off; split
    · exact le_rfl
    · exact pos_nn _ _ _
  · intro x; unfold off; split
    · exact pos_nn _ _ _
    · exact le_rfl
  · intro x; unfold off; split
    · positivity
    · apply a.cap; assumption

lemma off_cep (i : X) (hn : i ∉ tall q G (off q G J)) :
    10^12*cp q G i ≤ (10^12-1)*q := by
  have he : cp q G i = load G (off q G J) i + ∑ x ∈ G i ∩ J, posW q G x := by
    have hh : G i ∩ J = (G i).filter (· ∈ J) := by ext; simp
    rw [hh,sum_filter,cp,load,load,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ J <;> simp [off,h]
  have hl := a.partial_sum i
  have hq := a.scale.large
  simp only [tall,mem_filter,mem_univ,true_and] at hn
  omega

lemma rare : ∃ S : Finset X, (#S:ℤ) ≤ 10^39*(m*w^6) ∧ ∀ i ∉ S, Clear q w G i := by
  let L := univ.filter fun i => w^6 < |f q G i|
  let E := univ.filter fun i => q < 10^14 * errors G i
  have d := a.scale
  have hw := d.wp
  have hm := d.mpos
  have hq := d.qp
  have hl : (#L:ℤ) ≤ 10000*(m*w^6) := by
    apply le_of_mul_le_mul_right _ (show 0 < w^6 by positivity)
    have ht : (#L:ℤ)*w^6 ≤ 10000*q :=
      (cost_of_set (fun i => abs_nonneg (f q G i)) (fun i hi => le_of_lt
        (mem_filter.mp hi).2)).trans a.toDense.mass
    linarith only [ht,d.lower]
  have he : (#E:ℤ) ≤ 10^14*(m*w^6) := by
    have ht : (#E:ℤ)*q ≤ ∑ i, 10^14*errors G i :=
      cost_of_set (fun i => mul_nonneg (by norm_num) (er_nn G i))
        (fun i hi => le_of_lt (mem_filter.mp hi).2)
    rw [← mul_sum] at ht
    apply le_of_mul_le_mul_right _ hq
    linarith only [ht,er_sum a.toPlain,a.bounded,d.old_ratio,
      mul_le_mul_of_nonneg_left (d.power (i:=5) (j:=6) (by decide)) hq.le]
  let C := tall q G (clip q w G)
  let F := tall q G (off q G J)
  refine ⟨(L ∪ E) ∪ (C ∪ F),?_,?_⟩
  · have := card_union_le L E
    have := card_union_le C F
    have := card_union_le (L ∪ E) (C ∪ F)
    have hc : (#C:ℤ) ≤ 10^38*(m*w^6) := a.cap_clip
    have hf : (#F:ℤ) ≤ 10^38*(m*w^6) := a.cap_off
    omega
  · intro i hi
    simp only [mem_union,not_or] at hi
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hi
    refine ⟨?_,?_,?_,a.off_cep i h4⟩
    · simpa [L] using h1
    · simpa [E] using h2
    · exact le_of_lt (by simpa [C,tall] using h3)
end Prepared


end Removal

end
end HMY
