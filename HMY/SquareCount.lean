module

public import HMY.Squares
public import HMY.Deletion
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


/-- Count ordered pairs in a neighborhood falling inside the chosen set. -/
def touch (A : Board X X) (T : Finset X) (i : X) : ℤ := #(A i ∩ T)
def pairs (s : ℤ) := s*(s-1)
def toll (A : Board X X) (T : Finset X) : ℤ := ∑ i, pairs (touch A T i)

lemma pairs_nn (s : ℤ) : 0 ≤ pairs s := by
  unfold pairs
  rcases (show s ≤ 0 ∨ 1 ≤ s by omega) with h|h <;> nlinarith
lemma touch_nn (G : Board X X) (T : Finset X) (x : X) : 0 ≤ touch G T x := Int.natCast_nonneg _
lemma toll_nn (G : Board X X) (T : Finset X) : 0 ≤ toll G T :=
  sum_nonneg fun _ _ => pairs_nn _

lemma off_diagonal (S : Finset X) : (#S.offDiag:ℤ) = pairs (#S) := by
  have hd : #S ≤ #S*#S := by
    have : #S = 0 ∨ 1 ≤ #S := by omega
    rcases this with h|h <;> nlinarith
  rw [offDiag_card,Nat.cast_sub hd,Nat.cast_mul,pairs]
  ring

lemma fiber_card (g : Plain G) (w k : X) :
    (#((squares G).filter (fun z => z.1=w ∧ z.2.2.1=k)):ℤ) =
      pairs (touch (mute G w) (G w) k) := by
  rw [touch,← off_diagonal]
  congr 1
  refine card_bij' (fun z _ => (z.2.1,z.2.2.2)) (fun z _ => (w,z.1,k,z.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j,k',l⟩ h
    obtain ⟨h,hi,hk⟩ := mem_filter.mp h
    change i=w at hi
    change k'=k at hk
    subst i k'
    obtain ⟨a,b,c,d,e,f⟩ := in_squares.mp h
    exact mem_offDiag.mpr ⟨mem_inter.mpr ⟨mem_mute.mpr ⟨g.flip b,e.symm,g.ne a⟩,a⟩,
      mem_inter.mpr ⟨mem_mute.mpr ⟨c,e.symm,(g.ne d).symm⟩,g.flip d⟩,f⟩
  · rintro ⟨j,l⟩ h
    obtain ⟨h1,h2,hn⟩ := mem_offDiag.mp h
    obtain ⟨h1,a⟩ := mem_inter.mp h1
    obtain ⟨h2,d⟩ := mem_inter.mp h2
    obtain ⟨b,e,_⟩ := mem_mute.mp h1
    exact mem_filter.mpr ⟨in_squares.mpr
      ⟨a,g.flip b,(mem_mute.mp h2).1,g.flip d,e.symm,hn⟩,rfl,rfl⟩
  · rintro ⟨i,j,k',l⟩ h
    obtain ⟨_,hi,hk⟩ := mem_filter.mp h
    change i=w at hi
    change k'=k at hk
    subst i k'
    rfl
  · rintro ⟨x,y⟩ _; rfl

lemma first_card (g : Plain G) (w : X) :
    (#((squares G).filter (fun z => z.1=w)):ℤ) = toll (mute G w) (G w) := by
  have hh := card_eq_sum_card_fiberwise (s:=(squares G).filter (fun z => z.1=w))
    (t:=univ) (f:=fun z => z.2.2.1) (by intro x _; simp)
  rw [hh,Nat.cast_sum]
  simp only [filter_filter,fiber_card g,toll]

def rotateSq (z : Quad X) : Quad X := (z.2.1,z.2.2.1,z.2.2.2,z.1)

lemma rotate_card (G : Board X X) (p : Quad X → Prop) [DecidablePred p] :
    #((squares G).filter (fun z => p (rotateSq z))) = #((squares G).filter p) := by
  apply card_bij' (fun z _ => rotateSq z) (fun z _ => rotateSq (rotateSq (rotateSq z)))
  · rintro ⟨i,j,k,l⟩ h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨in_squares.mpr (in_squares.mp h).turn,hp⟩
  · rintro ⟨i,j,k,l⟩ h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨in_squares.mpr (in_squares.mp h).turn.turn.turn,hp⟩
  · intro z _; rfl
  · intro z _; rfl

lemma count_at_vertex (g : Plain G) (w : X) :
    (#(squares G):ℤ) = #(squares (mute G w)) + 4*toll (mute G w) (G w) := by
  have he (z : Quad X) (hz : z ∈ squares G) :
      (1:ℤ) = (if z ∈ squares (mute G w) then 1 else 0) +
        (if z.1=w then 1 else 0) + (if z.2.1=w then 1 else 0) +
        (if z.2.2.1=w then 1 else 0) + (if z.2.2.2=w then 1 else 0) := by
    rcases z with ⟨i,j,k,l⟩
    obtain ⟨a,b,c,d,e,f⟩ := in_squares.mp hz
    have h₁ := g.ne a
    have h₂ := g.ne b
    have h₃ := g.ne c
    have h₄ := g.ne d
    simp only [in_squares,around,mem_mute,a,b,c,d,true_and]
    grind
  have hh := sum_congr (s₁:=squares G) rfl he
  have h₂ : #{z ∈ squares G | z.2.1=w} = #{z ∈ squares G | z.1=w} :=
    rotate_card G (fun z => z.1=w)
  have h₃ : #{z ∈ squares G | z.2.2.1=w} = #{z ∈ squares G | z.2.1=w} :=
    rotate_card G (fun z => z.2.1=w)
  have h₄ : #{z ∈ squares G | z.2.2.2=w} = #{z ∈ squares G | z.2.2.1=w} :=
    rotate_card G (fun z => z.2.2.1=w)
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (square_sub (mute_en G w))] at hh
  rw [h₄,h₃,h₂,first_card g] at hh
  omega



lemma Plain.muted (g : Plain G) (w : X) : Plain (mute G w) := by
  refine ⟨sym_of_mem ?_,fun i h => g.diag _ (mute_en _ _ i h)⟩
  intro i j h
  rw [mem_mute] at h ⊢
  exact ⟨g.flip h.1,h.2.symm⟩

lemma Plain.mute_count (g : Plain G) (w : X) :
    marks (mute G w) = marks G - 2*(#(G w) : ℤ) := by
  have he : sheet G \ sheet (mute G w) = arrows w (G w) := by
    ext ⟨i,j⟩
    simp only [mem_sdiff,mem_sheet,mem_mute,mem_arrows]
    constructor
    · rintro ⟨h,hn⟩
      by_cases hi : i = w
      · subst i; exact Or.inl ⟨rfl,h⟩
      · have hj : j = w := by by_contra hh; exact hn ⟨h,hi,hh⟩
        subst j
        exact Or.inr ⟨rfl,g.flip h⟩
    · rintro (⟨e,h⟩|⟨e,h⟩)
      · subst i; simp [h]
      · subst j; simp [g.flip h]
  have hm := marks_diff G (mute G w)
  rw [loss_enlarge (mute_en _ _),loss,he,arrows_card _ _ (g.diag w)] at hm
  omega

lemma Plain.even_marks (g : Plain G) : ∃ m : ℤ, marks G = 2*m := by
  simpa [marks] using degree_even_on g.sym univ (fun i _ => g.diag i)

lemma pairs_nat (s : ℕ) : pairs s = 2*(((s.choose 2) : ℕ):ℤ) := by
  obtain ⟨m,hm⟩ := Nat.even_mul_pred_self s
  rw [Nat.choose_two_right]
  by_cases h : s = 0
  · simp [pairs,h]
  have ht : ((s:ℤ)*((s:ℤ)-1)) = ((s*(s-1):ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rw [pairs,ht]
  omega

lemma even_toll (G : Board X X) (T : Finset X) :
    toll G T = 2*∑ i, (((#(G i ∩ T)).choose 2):ℤ) := by
  simp only [toll,touch,pairs_nat,mul_sum]

theorem multiple_eight {G : Board X X} (g : Plain G) : ∃ t : ℤ, (#(squares G):ℤ) = 8*t := by
  by_cases hz : squares G = ∅
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨⟨w,j,k,l⟩,hh⟩ := ne_empty_iff_nonempty.mp hz
  have drop : #(squares (mute G w)) < #(squares G) := by
    apply card_lt_card
    refine ⟨square_sub (mute_en G w),fun he => ?_⟩
    exact (mem_mute.mp (in_squares.mp (he hh)).1).2.1 rfl
  obtain ⟨m,hm⟩ := multiple_eight (g.muted w)
  rw [count_at_vertex g w,hm,even_toll]
  rw [← mul_assoc 4,show (4:ℤ)*2=8 from rfl,← mul_add]
  exact ⟨_,rfl⟩
termination_by #(squares G)
decreasing_by exact drop

def copies (G : Board X X) : ℕ := #(squares G) / 8

lemma full_count (g : Plain G) : (#(squares G):ℤ) = 8*(copies G:ℤ) := by
  obtain ⟨m,hm⟩ := multiple_eight g
  unfold copies
  omega

lemma copies_mono (en : Enlarge G B) : copies G ≤ copies B :=
  Nat.div_le_div_right (card_le_card (square_sub en))

lemma copies_free (g : Plain G) : copies G = 0 ↔ Free G := by
  have := full_count g
  rw [← empty_squares g,← card_eq_zero]
  omega

lemma attachment_count {w : X} (g : Plain G) (hs : Free (mute G w)) :
    2*(copies G:ℤ) = toll (mute G w) (G w) := by
  have h := count_at_vertex g w
  rw [(empty_squares (g.muted w)).mpr hs,card_empty,full_count g] at h
  omega


end
end HMY
