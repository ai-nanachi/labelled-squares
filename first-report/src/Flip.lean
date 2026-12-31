/- Choose an inverted pair of least horizontal gap, and interchange
   its two abscissae. Ties in the choice of pair need no genericity. -/
import SingleCrossing

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}


def inv (p q : Frame n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun z => (p z.1).re < (p z.2).re ∧ (q z.2).re < (q z.1).re

theorem inversion : (i,j)∈inv p q ↔
    (p i).re < (p j).re ∧ (q j).re < (q i).re := by
  simp [inv]

structure Adj (p q : Frame n) (i j : Fin n) : Prop where
  before : (p i).re < (p j).re
  after : (q j).re < (q i).re
  gap : ∀ k, (p i).re < (p k).re → (p k).re < (p j).re → False

theorem pick (hq : Reg q) (h : (inv p q).Nonempty) : ∃ i j, Adj p q i j := by
  obtain ⟨⟨a,b⟩,e,d⟩ := Finset.exists_min_image (inv p q)
    (fun z => (p z.2).re - (p z.1).re) h
  obtain ⟨x,y⟩ := inversion.mp e
  refine ⟨a,b,x,y,?_⟩
  intro k f g
  have ak : a≠k := fun z => f.ne (by rw [z])
  rcases lt_or_gt_of_ne (hq.ne ak) with v|v
  · have u := d (k,b) (inversion.mpr ⟨g,y.trans v⟩)
    dsimp only at u
    linarith
  · have u := d (a,k) (inversion.mpr ⟨f,v⟩)
    dsimp only at u
    linarith

def move (p : Frame n) (i j : Fin n) : Frame n := fun a =>
  ⟨(p (Equiv.swap i j a)).re,(p a).im⟩

theorem Reg.moveReg (h : Reg p) (i j : Fin n) : Reg (move p i j) :=
  h.comp (Equiv.swap i j).injective

theorem Adj.neq (s : Adj p q i j) : i ≠ j :=
  fun e => s.before.ne (by rw [e])

theorem Adj.flipped (s : Adj p q i j) : (move p i j j).re < (move p i j i).re := by
  simpa [move] using s.before

theorem Adj.kept (s : Adj p q i j) (hp : Reg p) {a b : Fin n}
    (h : (p a).re < (p b).re) (z : (a,b)≠(i,j)) :
    (move p i j a).re < (move p i j b).re := by
  change (p (Equiv.swap i j a)).re < (p (Equiv.swap i j b)).re
  have ab : a≠b := fun e => h.ne (by rw [e])
  by_cases ai : a=i
  · subst a
    have bj : b≠j := fun e => z (by rw [e])
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ab.symm bj]
    exact (lt_or_gt_of_ne (hp.ne bj.symm)).resolve_right (s.gap b h)
  by_cases aj : a=j
  · subst a
    have bi : b≠i := fun e => s.before.not_ge (by rw [e] at h;exact h.le)
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne bi ab.symm]
    exact s.before.trans h
  rw [Equiv.swap_apply_of_ne_of_ne ai aj]
  by_cases bi : b=i
  · subst b;rw [Equiv.swap_apply_left];exact h.trans s.before
  by_cases bj : b=j
  · subst b;rw [Equiv.swap_apply_right]
    exact (lt_or_gt_of_ne (hp.ne ai)).resolve_right (fun e => s.gap a e h)
  · rw [Equiv.swap_apply_of_ne_of_ne bi bj];exact h

theorem Adj.fewer (s : Adj p q i j) (hp : Reg p) :
    (inv (move p i j) q).card < (inv p q).card := by
  apply Finset.card_lt_card
  have h : inv (move p i j) q ⊆ inv p q := by
    rintro ⟨a,b⟩ z
    obtain ⟨d,e⟩ := inversion.mp z
    have ab : a≠b := fun h => e.ne (by rw [h])
    refine inversion.mpr ⟨?_,e⟩
    rcases lt_or_gt_of_ne (hp.ne ab) with f|f
    · exact f
    · have t : (b,a) ≠ (i,j) := by
        intro v
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
        exact e.not_ge s.after.le
      exact (d.not_ge (s.kept hp f t).le).elim
  apply (Finset.ssubset_iff_of_subset h).mpr
  exact ⟨(i,j),inversion.mpr ⟨s.before,s.after⟩,fun u => s.flipped.not_ge (inversion.mp u).1.le⟩

#print axioms pick
#print axioms Adj.fewer

end LabelledSquare.Crossing
