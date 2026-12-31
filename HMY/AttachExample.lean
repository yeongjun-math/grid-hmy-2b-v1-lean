module

public import HMY.Supersaturation
public import HMY.Extremal
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


variable {T : Finset X}

lemma add_plain (g : Plain G) (T : Finset X) : Plain (addPoint G T) := by
  refine ⟨point_sym g.sym _,?_⟩
  rintro (_|i)
  · exact point_nn
  · exact fun h => g.diag _ (point_ss.mp h)

lemma mute_added (G : Board X X) (T : Finset X) :
    mute (addPoint G T) none = addPoint G ∅ := by
  funext x
  ext y
  rcases x with _|i <;> rcases y with _|j <;> simp

lemma muted_touch (G : Board X X) (T : Finset X) (i : X) :
    touch (addPoint G ∅) (T.image some) (some i) = touch G T i := by
  have he : addPoint G ∅ (some i) ∩ T.image some = (G i ∩ T).image some := by
    ext j
    cases j <;> simp [addPoint]
  rw [touch,touch,he,card_image_of_injective _ (Option.some_injective _)]

lemma count_added (g : Simple G) (T : Finset X) :
    2*(copies (addPoint G T):ℤ) = toll G T := by
  have hz : Free (mute (addPoint G T) none) := by
    rw [mute_added]
    exact point_free g.free g.sym (fun x h => False.elim (notMem_empty x h))
  rw [attachment_count (add_plain g.plain _) hz,mute_added,
    show addPoint G T none = T.image some from rfl,toll,Fintype.sum_option]
  have h0 : touch (addPoint G ∅) (T.image some) none = 0 := by simp [touch,addPoint]
  simp only [h0,show pairs 0=0 from rfl,zero_add,muted_touch,toll]

lemma add_count (G : Board X X) (T : Finset X) :
    marks (addPoint G T) = marks G + 2*(#T:ℤ) := by
  have he := def_new 0 G T
  rw [deficit_eq,deficit_eq,Fintype.card_option,Nat.cast_add,Nat.cast_one] at he
  linarith

lemma transport_plain (e : X ≃ Y) (g : Plain G) : Plain (transport e G) :=
  ⟨sym_of_mem (fun _ _ h => (mem_transport _ _ _ _).mpr (g.flip ((mem_transport _ _ _ _).mp h))),
    fun _ h => g.diag _ ((mem_transport _ _ _ _).mp h)⟩

lemma transport_copies (e : X ≃ Y) (G : Board X X) : copies (transport e G) = copies G := by
  unfold copies
  congr 1
  let act {U V : Type} (h : U ≃ V) (p : Quad U) : Quad V :=
    (h p.1,h p.2.1,h p.2.2.1,h p.2.2.2)
  refine card_bij' (fun z _ => act e.symm z) (fun z _ => act e z) ?_ ?_ ?_ ?_
  · rintro ⟨i,j,k,l⟩ h
    simpa [act,around,mem_transport] using h
  · rintro ⟨i,j,k,l⟩ h
    simpa [act,around,mem_transport] using h
  · rintro ⟨i,j,k,l⟩ _; simp [act]
  · rintro ⟨i,j,k,l⟩ _; simp [act]

namespace Affine
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def fan (S : Finset F) : Finset (Point F) := insert (tip F) (S.image ray)
lemma fan_card (S : Finset F) : #(fan S) = #S+1 := by
  rw [fan,card_insert_of_notMem (by simp [tip,ray]),card_image_of_injective _ ray_inj]

lemma fan_loops [CharP F 2] (S : Finset F) :
    fan S ∩ loops (mat F) = {tip F} := by
  ext x
  rcases x with _|(a|⟨a,b⟩) <;> simp [fan,absolute,tip,ray,pt]

lemma fan_inc [CharP F 2] (S : Finset F) :
    incSum (base F) (fan S) (fan S ∩ loops (mat F)) = (#S:ℤ) := by
  have g := (polar F).simple
  have he : base F (tip F) ∩ fan S = S.image ray := by
    ext x
    rcases x with _|(a|⟨a,b⟩) <;> simp [base,mat,fan,tip,ray]
  rw [fan_loops,inc_swap g.sym,incSum,sum_singleton,touch,he,card_image_of_injective _ ray_inj]

lemma fan_toll [CharP F 2] (r : Arith (ord F)) (S : Finset F) :
    toll (base F) (fan S) = pairs (#S) := by
  have hq := r.large.base
  have p : PlaneData (ord F) (base F) (mat F) :=
    ⟨by omega,r.even,card_point _,off_looped (free _) (sym _),reg _⟩
  rw [p.toll_graph,fan_inc,fan_card,Nat.cast_add,Nat.cast_one,pairs,pairs]
  ring

def more (S : Finset F) := addPoint (base F) (fan S)

theorem many_edges [CharP F 2] (r : Arith (ord F)) (S : Finset F) :
    Plain (more S) ∧ marks (more S) = target (ord F) + 2*((#S:ℤ)+1) ∧
      copies (more S) = (#S).choose 2 := by
  have g := (polar F).simple
  have he := count_added g (fan S)
  rw [fan_toll r,pairs_nat] at he
  refine ⟨add_plain g.plain _,?_,?_⟩
  · rw [more,add_count,base_count,fan_card,Nat.cast_add,Nat.cast_one]
  · unfold more
    omega
end Affine


end
end HMY
