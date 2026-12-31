module

public import HMY.TwoPack
public import HMY.ExtraSum
@[expose] public section

namespace HMY
open Finset
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {B A G : Board X X}
variable {q h : ℤ}
set_option linter.unusedSectionVars false


lemma Looped.loop_sum (l : Looped G B) : marks B = marks G + #(loops B) := by
  have ht (i : X) : (#(B i) : ℤ) = (#(G i) : ℤ) +
      if i ∈ loops B then (1:ℤ) else 0 := by
    by_cases he : i ∈ B i
    · have hb : B i = insert i (G i) := by
        ext x
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · by_cases hn : x = i
          · exact mem_insert.mpr (Or.inl hn)
          · exact mem_insert_of_mem (l.off hx hn)
        · rcases mem_insert.mp hx with h|h
          · exact h.symm ▸ he
          · exact l.en _ h
      rw [ite_eq_left (mem_loops.mpr he),hb,card_insert_of_notMem (l.simple.diag i)]
      omega
    · have hb : G i = B i := Subset.antisymm (l.en i)
        (fun _ hx => l.off hx (fun e => he (e ▸ hx)))
      simp [hb,he]
  have he := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  rw [sum_add_distrib,sum_boole] at he
  simpa [marks,loops] using he

lemma Looped.def_loop (l : Looped G B) (q : ℤ) : deficit q G = deficit q B + #(loops B) := by
  rw [deficit_eq,deficit_eq,l.loop_sum]
  omega

structure Arith (q : ℤ) : Prop where
  large : Large q
  sides : TwoSides q
  minus : ¬ IsSquare (q-1)

lemma Arith.even (r : Arith q) : 2 ∣ q := r.sides.even

lemma Arith.ofFour (w : Large q) (h : 4 ∣ q) : Arith q := by
  refine ⟨w,TwoSides.ofFour h,?_⟩
  obtain ⟨l,hl⟩ := h
  rintro ⟨r,e⟩
  let m := r/2
  rcases (show r=2*m ∨ r=2*m+1 by unfold m; omega) with hr|hr
  · have hs : r*r = 4*(m*m) := by rw [hr]; ring
    omega
  · have hs : r*r = 4*(m*m+m)+1 := by rw [hr]; ring
    omega

theorem Arith.no_extra (r : Arith q)
    (sx : (Fintype.card X:ℤ)=q^2+q+1+1)
    (C : Board X X) (hf : Free C) (hs : dual C=C) (hr : Regular q C) : False :=
  r.minus (OneExtra.square_minus ⟨r.even,sx,hf,hs,hr⟩ (by have := r.large.base; omega))

namespace Budget
variable (d : Budget q h G B)
include d
lemma augment_one (hS : (thin q B).Nonempty) :
    ∃ C : Board (Option X) (Option X), Free C ∧ dual C = C ∧ Regular q C ∧
      (#(loops C) : ℤ) ≤ deficit q G - q + 1 := by
  obtain ⟨p,hz⟩ := d.one_pack d.only_one hS
  let T := thin q B
  let A := addPoint B T
  have hq := d.a.w.base
  have hh := d.a.e.top
  have hl := d.base
  have he : deficit q B = (#T : ℤ) := by
    rw [d.total_count,hz,card_empty,Nat.cast_zero,add_zero]
  have hv : f q A none = q+1-(#T : ℤ) := f_new _ _ _
  have h1 : q-10^18 ≤ (#T : ℤ) := p.low
  have h2 : (#T : ℤ) ≤ q+1 := p.high
  have zero (x : X) : f q A (some x) = 0 := by
    rw [show A = addPoint B T from rfl,f_old,d.f_binary,hz]
    simp [T]
  have hm : ∀ x, 0 ≤ f q A x := by
    rintro (_|x)
    · omega
    · exact (zero x).ge
  have hd : deficit q A ≤ 10^20 := by
    rw [show A = addPoint B T from rfl,def_new,he]
    omega
  obtain ⟨hc,hs,hf⟩ := complete_cost (point_sym d.a.e.sym T)
    (point_free d.a.e.free d.a.e.sym p.pack) hm (card_new d.a.e.size) d.a.w
    (by omega) (by omega) hd
  refine ⟨fill A,hc.2.1,hs,hc.2.2,?_⟩
  have ht : thin q A ⊆ {none} := by
    rintro (_|x) hx
    · exact mem_singleton_self _
    · rw [mem_thin,zero x] at hx
      omega
  have hn : f q A none ≤ (#(thin q A) : ℤ) := hf none
  have ha := card_le_card ht
  rw [card_singleton] at ha
  have hsub : loops (fill A) ⊆ insert none ((loops B).image some) := by
    rintro (_|x) hx
    · exact mem_insert_self _ _
    · rw [mem_loops,full_same hc.1 hc.2.2 (zero x)] at hx
      exact mem_insert_of_mem (mem_image_of_mem some (mem_loops.mpr (point_ss.mp hx)))
  have := card_le_card hsub
  have := card_insert_le none ((loops B).image some)
  have := card_image_le (s := loops B) (f := some)
  have := d.a.l.def_loop q
  omega

theorem regular_base (r : Arith q)
    (gap : (Fintype.card (Option X) : ℤ) = q^2+q+1+2 →
      ∀ C : Board (Option X) (Option X), Free C → dual C = C → Regular q C →
        deficit q G - q + 1 < (#(loops C) : ℤ)) : h = 0 ∧ Regular q B := by
  have h0 := d.base
  have h1 := d.a.e.top
  have hz : thin q B = ∅ := by
    by_contra! ht
    obtain ⟨C,hC,hs,hr,hl⟩ := d.augment_one ht
    have hx := card_new d.a.e.size
    rcases (show h = 0 ∨ h = 1 by omega) with e|e
    · exact r.no_extra (by rw [hx,e]; ring) C hC hs hr
    · exact (gap (by rw [hx,e]; ring) C hC hs hr).not_ge hl
  have hr : Regular q B := by
    have hn (x : X) : f q B x = 0 := by
      have := d.a.lo x
      have he : x ∉ thin q B := by simp [hz]
      rw [mem_thin] at he
      omega
    exact ⟨hn,by rw [d.a.e.sym]; exact hn⟩
  refine ⟨?_,hr⟩
  by_contra hn
  have hs := d.a.e.size
  exact r.no_extra (by omega) B d.a.e.free d.a.e.sym hr
end Budget

theorem structural_from_trace (g : Simple G) (ex : Exchange G) (r : Arith q)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (tot : deficit q G ≤ 2*q-2) (dm : ∀ i, q < 10*(#(G i) : ℤ))
    (gap : (Fintype.card (Option X) : ℤ) = q^2+q+1+2 →
      ∀ C : Board (Option X) (Option X), Free C → dual C = C → Regular q C →
        deficit q G - q + 1 < (#(loops C) : ℤ)) :
    (∃ i w S T, SplitSets q G i w S T) ∨
    (h = 0 ∧ ∃ B, Looped G B ∧ Regular q B) := by
  have hq := r.large.base
  have e := initial_bounds g.free g.sym (by omega) (by omega) h₁ sz (by omega) dm
  have s := sparse_diagonal e r.large g ex
  rcases s.dichotomy with he|hp
  · exact Or.inl he
  obtain ⟨B,hB⟩ := s.tighten hp
  obtain ⟨hz,hr⟩ := Budget.regular_base ⟨hB,tot,h₀⟩ r gap
  exact Or.inr ⟨hz,B,hB.l,hr⟩


theorem structural_bound (g : Simple G) (ex : Exchange G) (r : Arith q)
    (sz : (Fintype.card X : ℤ) = q^2+q+1+h) (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (tot : deficit q G ≤ 2*q-4) (dm : ∀ i, q < 10*(#(G i) : ℤ)) :
    (∃ i w S T, SplitSets q G i w S T) ∨
    (h = 0 ∧ ∃ B, Looped G B ∧ Regular q B) := by
  apply structural_from_trace g ex r sz h₀ h₁ (by omega) dm
  intro hs C hc hC hr
  have hq := r.large.base
  have := two_trace r.sides (by omega) hs C hc hC hr
  omega

end
end HMY
