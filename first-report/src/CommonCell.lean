/- Reconstruct a common carrier in the genuine grid from a family
   of admissible integer corners. An intersection of the label boxes
   would already force a collision at a mixed integer corner. -/
import Diamond
import Fan
import GridEvaluation

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Hull
open Corners Box

variable {n : ℕ} {x y z r : V n} {c : DF n}

structure Valid (x : V n) : Prop where
  bound : ∀ d, x d ≤ 3
  inj : Function.Injective (num x)

theorem valid_of_at (h : At c x) : Valid x :=
  ⟨h.bound,fun _ _ e => Classical.byContradiction fun ne => h.different h ne e⟩

theorem all_axis {a b c d : ℕ}
    (s : a ≤ b+1 ∧ b ≤ a+1) (t : c ≤ d+1 ∧ d ≤ c+1)
    (g : ¬(Motion.Earlier a b c d ∨ Motion.Earlier c d a b)) :
    ∃ q, (q=a ∨ q=b) ∧ (q=c ∨ q=d) := by
  unfold Motion.Earlier at g
  by_cases h : (a=c ∨ a=d)
  · exact ⟨a,Or.inl rfl,h⟩
  exact ⟨b,Or.inr rfl,by omega⟩

theorem separation (h : Tight x z) (ok : ∀ w, Mixed x z w → Valid w)
    {i j : Fin n} (ne : i≠j) :
    ∃ d, Motion.Earlier (x (i,d)) (z (i,d)) (x (j,d)) (z (j,d)) ∨
         Motion.Earlier (x (j,d)) (z (j,d)) (x (i,d)) (z (i,d)) := by
  by_contra bad
  have meet (d : Fin 2) := all_axis (h (i,d)) (h (j,d)) (fun e => bad ⟨d,e⟩)
  let w : V n := fun d => if d.1=i ∨ d.1=j then (meet d.2).choose else x d
  have m : Mixed x z w := by
    rintro ⟨k,d⟩
    by_cases a : k=i
    · subst k; simpa [w] using (meet d).choose_spec.1
    by_cases b : k=j
    · subst k; simpa [w] using (meet d).choose_spec.2
    exact Or.inl (by simp [w,a,b])
  exact ne ((ok w m).inj (by simp [num,w]))

theorem carrier_of_mixed (h : Tight x z) (ok : ∀ w, Mixed x z w → Valid w) :
    ∃ c : DF n, ∀ w, Mixed x z w → At c w := by
  have a := ok x (fun _ => Or.inl rfl)
  have b := ok z (fun _ => Or.inr rfl)
  let μ := Measurement.mid
  have g : Grid (mix (asBoard x) (asBoard z) μ) := by
    constructor
    · intro i d
      have l := Motion.le_between (Nat.zero_le (x (i,d))) (Nat.zero_le (z (i,d))) μ
      have u := Motion.between_le (a.bound (i,d)) (b.bound (i,d)) μ
      change 0 ≤ Motion.between _ _ μ ∧ Motion.between _ _ μ ≤ 3
      exact ⟨by simpa using l,by simpa using u⟩
    · intro i j e
      apply (disjoint_iff _ _).mpr
      obtain ⟨d,q⟩ := separation h ok e
      refine ⟨d,?_⟩
      rcases q with u|u
      · exact Or.inl (u.gap (a.bound _) μ μ)
      · exact Or.inr (u.gap (a.bound _) μ μ)
  refine ⟨⟨_,g⟩,?_⟩
  intro w mw d
  change |(w d:ℝ)-((1-1/2)*(x d:ℝ)+(1/2)*(z d:ℝ))| < 1
  have e : (x d:ℝ) ≤ (z d:ℝ)+1 := by exact_mod_cast (h d).1
  have f : (z d:ℝ) ≤ (x d:ℝ)+1 := by exact_mod_cast (h d).2
  rcases mw d with l|l <;> rw [l,abs_lt] <;> constructor <;> linarith

theorem carrier_edge (a : Valid x) (b : Valid y) (e : Next x y) :
    ∃ c : DF n, At c x ∧ At c y := by
  have ok : ∀ w, Mixed x y w → Valid w := by
    obtain ⟨d,h,_⟩ := e
    intro w k
    have g : Off d w x := fun i ni => (k i).elim id (fun l => l.trans (h i ni).symm)
    rcases k d with t|t
    · exact (g.eq t).symm ▸ a
    · exact ((g.trans h).eq t).symm ▸ b
  obtain ⟨c,f⟩ := carrier_of_mixed e.tight ok
  exact ⟨c,f _ (fun _ => Or.inl rfl),f _ (fun _ => Or.inr rfl)⟩

open scoped Classical in
def price (x y : V n) : Chain.Target (DF n) :=
  if h : ∃ c : DF n, At c x ∧ At c y then
    part (corner h.choose_spec.1) (corner h.choose_spec.2)
  else 0

theorem price_eq (a : At c x) (b : At c y) :
    price x y=part (corner a) (corner b) := by
  rw [price,dite_eq_left (show ∃ c : DF n, At c x ∧ At c y from ⟨c,a,b⟩)];rfl

theorem price_add (a : At c x) (b : At c y) (d : At c z) :
    price x z=price x y+price y z := by
  rw [price_eq a d,price_eq a b,price_eq b d]
  exact part_triangle (corner a) (corner b) (corner d)

theorem price_nil (a : At c x) : price x x = 0 := by
  rw [price_eq a a];exact chord_zero _

theorem price_cancel (a : Valid x) (b : Valid y) (e : Next x y) :
    price x y + price y x = 0 := by
  obtain ⟨_,u,v⟩ := carrier_edge a b e
  exact (price_add u v u).symm.trans (price_nil u)

theorem price_square (a : Valid x) (b : Valid y) (d : Valid r) (f : Valid z)
    (u : Next x y) (v : Next y z) (j : Next x r) (k : Next r z) :
    price x y+price y z=price x r+price r z := by
  by_cases e : x=z
  · subst z;rw [price_cancel a b u,price_cancel a d j]
  by_cases m : y=r
  · rw [m]
  obtain ⟨h,l,g,t⟩ := quad u v j k e m
  have all (w : V n) (q : Mixed x z w) : Valid w := by
    rcases t w q with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨c,p⟩ := carrier_of_mixed h all
  have fx := p x (fun _ => Or.inl rfl)
  have fz := p z (fun _ => Or.inr rfl)
  exact (price_add fx (p _ l) fz).symm.trans (price_add fx (p _ g) fz)

#print axioms price_square
end LabelledSquare.Hull
