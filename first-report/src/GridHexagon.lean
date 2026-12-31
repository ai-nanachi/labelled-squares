/- Geometry of a six-step circuit in a product of integer rays.
   A circuit without an opposite chord runs along three independent
   coordinate directions and then takes their inverses in order. -/
import Diamond

namespace LabelledSquare.Hex
open Box
variable {D : Type} {a b c d e f : Vtx D} {p q r : D}

structure Axis (p : D) (a b : Vtx D) : Prop where
  off : Off p a b
  unit : a p+1=b p ∨ b p+1=a p

theorem Axis.step (h : Axis p a b) : Next a b := ⟨p,h.off,h.unit⟩
theorem Axis.ne (h : Axis p a b) : a p≠b p := by have := h.unit;omega
theorem Axis.rev (h : Axis p a b) : Axis p b a := ⟨h.off.symm,h.unit.symm⟩
theorem axis (h : Next a b) : ∃ i, Axis i a b :=
  h.imp fun _ k => ⟨k.1,k.2⟩

theorem located (h : Next a b) (i : D) (k : a i ≠ b i) : Axis i a b := by
  obtain ⟨j,t⟩ := axis h
  by_cases e : i=j
  · exact e.symm ▸ t
  · exact (k (t.off i e)).elim

theorem copied (h : Next a b) (g : ∀ i, a i+d i=b i+c i) : Next c d := by
  obtain ⟨i,s⟩ := axis h
  refine ⟨i,?_,?_⟩
  · intro j n
    have := s.off j n
    have := g j
    omega
  · have := s.unit
    have := g i
    omega

theorem cancel_on (h : Next a b) (g : Next c d) (i : D)
    (k : (a i<b i ∧ d i<c i) ∨ (b i<a i ∧ c i<d i)) :
    ∀ j, a j+c j=b j+d j := by
  have v := located h i (by omega)
  have w := located g i (by omega)
  intro j
  by_cases s : j=i
  · subst j;have := v.unit;have := w.unit;omega
  · rw [v.off j s,w.off j s]

/-- A three-edge subpath with no chord cannot reverse any coordinate. -/
theorem monotone (ab : Next a b) (bc : Next b c) (cd : Next c d) (no : ¬Next a d)
    (i : D) : (a i≤b i ∧ b i≤c i ∧ c i≤d i) ∨ (d i≤c i ∧ c i≤b i ∧ b i≤a i) := by
  have first : ¬ ((a i<b i ∧ c i<b i) ∨ (b i<a i ∧ b i<c i)) := by
    intro op
    apply no
    apply copied cd
    intro j
    have := cancel_on ab bc i op j
    omega
  have middle : ¬ ((a i<b i ∧ d i<c i) ∨ (b i<a i ∧ c i<d i)) := by
    intro op
    apply no
    apply copied bc
    intro j
    have := cancel_on ab cd i op j
    omega
  have last : ¬ ((b i<c i ∧ d i<c i) ∨ (c i<b i ∧ c i<d i)) := by
    intro op
    apply no
    apply copied ab
    intro j
    have := cancel_on bc cd i op j
    omega
  omega

structure Chordless (a b c d e f : Vtx D) : Prop where
  ab : Next a b
  bc : Next b c
  cd : Next c d
  de : Next d e
  ef : Next e f
  fa : Next f a
  ad : ¬Next a d
  be : ¬Next b e
  cf : ¬Next c f

namespace Chordless
variable (h : Chordless a b c d e f)
include h

theorem rot : Chordless b c d e f a :=
  ⟨h.bc,h.cd,h.de,h.ef,h.fa,h.ab,h.be,h.cf,fun k => h.ad k.symm⟩

theorem half : Chordless d e f a b c := h.rot.rot.rot

theorem stripe (k : Axis p a b) :
    c p=b p ∧ d p=b p ∧ e p=a p ∧ f p=a p := by
  have he := monotone h.ab h.bc h.cd h.ad p
  have hs := monotone h.ef h.fa h.ab (fun q => h.be q.symm) p
  have ht := h.de.tight p
  have hn := k.unit
  omega

theorem opposite (k : Axis p a b) : Axis p d e := by
  have g := h.stripe k
  obtain ⟨i,v⟩ := axis h.de
  by_cases x : p=i
  · exact x.symm ▸ v
  · have := v.off p x
    exact (k.ne (by omega)).elim

theorem separate (u : Axis p a b) (v : Axis q b c) (w : Axis r c d) :
    p≠q ∧ q≠r ∧ p≠r := by
  have g := h.stripe u
  have j := h.rot.stripe v
  refine ⟨?_,?_,?_⟩
  · rintro rfl;exact v.ne g.1.symm
  · rintro rfl;exact w.ne j.1.symm
  · rintro rfl;exact w.ne (g.1.trans g.2.1.symm)

variable [DecidableEq D]

theorem corners (u : Axis p a b) (v : Axis q b c) (w : Axis r c d) :
    Axis q (put a q (c q)) a ∧ Axis p (put a q (c q)) c ∧ Axis r (put a q (c q)) e := by
  obtain ⟨pq,qr,pr⟩ := h.separate u v w
  obtain ⟨cp,dp,ep,_⟩ := h.stripe u
  obtain ⟨_,eq,_,_⟩ := h.rot.stripe v
  have m : Axis p (put a q (c q)) c := by
    refine ⟨?_,?_⟩
    · intro i k
      by_cases s : i=q
      · subst i;exact at_put ..
      · rw [put,ite_eq_right s,u.off i k,v.off i s]
    · rw [put,ite_eq_right pq,cp]
      exact u.unit
  have l : Axis p d e := h.opposite u
  refine ⟨⟨(put_off _ _ _).symm,?_⟩,m,⟨?_,?_⟩⟩
  · rw [at_put,u.off q pq.symm]
    exact v.unit.symm
  · intro i k
    by_cases t : i=p
    · subst i;rw [put,ite_eq_right pq,ep]
    · rw [m.off i t,w.off i k,l.off i t]
  · rw [m.off r pr.symm,←l.off r pr.symm]
    exact w.unit

theorem changes (u : Axis p a b) (v : Axis q b c) (w : Axis r c d) (i : D) :
    put a q (c q) i ≠ put d q (f q) i ↔ i=p ∨ i=q ∨ i=r := by
  obtain ⟨pq,qr,pr⟩ := h.separate u v w
  constructor
  · intro z
    by_contra he
    simp only [not_or] at he
    exact z (by rw [put,put,ite_eq_right he.2.1,ite_eq_right he.2.1,u.off i he.1,v.off i he.2.1,
      w.off i he.2.2])
  · rintro (rfl|rfl|rfl)
    · rw [put,put,ite_eq_right pq,ite_eq_right pq,(h.stripe u).2.1];exact u.ne
    · rw [at_put,at_put,(h.rot.stripe v).2.2.1];exact Ne.symm v.ne
    · rw [put,put,ite_eq_right qr.symm,ite_eq_right qr.symm,u.off _ pr.symm,v.off _ qr.symm]
      exact w.ne

end Chordless
#print axioms Chordless.corners
#print axioms Chordless.changes
end LabelledSquare.Hex
