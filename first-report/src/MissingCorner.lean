/- Of the two missing corners of any chordless six-step circuit, at least
   one is valid. This is the only place the two spatial dimensions matter. -/
import GridHexagon
import CommonCell

namespace LabelledSquare.Hex
open Corners Box Hull
variable {n : ℕ} {p q r : D n} {x y a b c d e f : V n}

/-- There is a valid grid vertex agreeing with x off the specified axis. -/
def Port (x : V n) (p : D n) := ∃ a : V n, Valid a ∧ Off p x a

theorem Port.hit {i j : Fin n} (k : i≠j) (v : num x i=num x j) (m : Port x p) :
    p.1=i ∨ p.1=j := by
  obtain ⟨a,h,w⟩ := m
  by_contra z
  rw [not_or] at z
  apply k
  apply h.inj
  rw [←off_num w (Ne.symm z.1),←off_num w (Ne.symm z.2),v]

theorem Port.bounds (h : Port x p) (k : Port x q) (pq : p≠q) :
    ∀ i, x i≤3 := by
  obtain ⟨a,v,s⟩ := h
  obtain ⟨b,u,t⟩ := k
  intro i
  by_cases j : i=p
  · subst i;rw [t p pq];exact u.bound p
  · rw [s i j];exact v.bound i

/-- If x is forbidden, then every repair changes one of the two
    colliding labels. Two different labels pin down that pair. -/
theorem conflict (pq : p.1 ≠ q.1) (h : Port x p) (k : Port x q) (m : Port x r)
    (w : ¬Valid x) :
    (r.1=p.1 ∨ r.1=q.1) ∧ ∀ u : Fin 2, x (p.1,u)=x (q.1,u) := by
  have ne : p≠q := fun e => pq (congrArg Prod.fst e)
  have limit := h.bounds k ne
  have t : ¬ Function.Injective (num x) := fun u => w ⟨limit,u⟩
  unfold Function.Injective at t
  push Not at t
  obtain ⟨i,j,e,v⟩ := t
  have z := h.hit v e
  have z' := k.hit v e
  have z'' := m.hit v e
  have u : (r.1=p.1 ∨ r.1=q.1) ∧ num x p.1=num x q.1 := by
    rcases z with u|u <;> rcases z' with a|a
    · exact (pq (u.trans a.symm)).elim
    · rw [u,a];exact ⟨z'',e⟩
    · rw [u,a];exact ⟨z''.symm,e.symm⟩
    · exact (pq (u.trans a.symm)).elim
  refine ⟨u.1,?_⟩
  have g := u.2
  have := limit (p.1,0)
  have := limit (q.1,0)
  unfold num at g
  intro k
  rcases (show k=0 ∨ k=1 by omega) with hk|hk <;> rw [hk] <;> omega

theorem shared (pq : p≠q) (qr : q≠r) (pr : p≠r) (same : p.2=q.2)
    (hx : Port x p) (kx : Port x q) (mx : Port x r)
    (hy : Port y p) (ky : Port y q) (my : Port y r)
    (delta : ∀ i, x i≠y i ↔ i=p ∨ i=q ∨ i=r) : Valid x ∨ Valid y := by
  by_contra h
  rw [not_or] at h
  have labels : p.1≠q.1 := fun t => pq (Prod.ext t same)
  obtain ⟨l,t⟩ := conflict labels hx kx mx h.1
  obtain ⟨_,u⟩ := conflict labels hy ky my h.2
  have dr := (delta r).mpr (Or.inr (Or.inr rfl))
  rcases l with a|a
  · have k : x (q.1,r.2)≠y (q.1,r.2) := by
      rw [←t,←u,←a];exact dr
    rcases (delta _).mp k with g|g|g
    · exact labels (congrArg Prod.fst g).symm
    · exact pr (Prod.ext a.symm (same.trans (congrArg Prod.snd g).symm))
    · exact labels (a.symm.trans (congrArg Prod.fst g).symm)
  · have k : x (p.1,r.2)≠y (p.1,r.2) := by
      rw [t,u,←a];exact dr
    rcases (delta _).mp k with g|g|g
    · exact qr (Prod.ext a.symm (same.symm.trans (congrArg Prod.snd g).symm))
    · exact labels (show (p.1,r.2).1=q.1 from congrArg Prod.fst g)
    · exact labels ((congrArg Prod.fst g).trans a)

theorem either_corner (pq : p≠q) (qr : q≠r) (pr : p≠r)
    (hx : Port x p) (kx : Port x q) (mx : Port x r)
    (hy : Port y p) (ky : Port y q) (my : Port y r)
    (delta : ∀ i, x i≠y i ↔ i=p ∨ i=q ∨ i=r) : Valid x ∨ Valid y := by
  rcases (show p.2=q.2 ∨ q.2=r.2 ∨ r.2=p.2 by omega) with k|k|k
  · exact shared pq qr pr k hx kx mx hy ky my delta
  · apply shared qr pr.symm pq.symm k kx mx hx ky my hy
    intro i
    rw [delta];tauto
  · apply shared pr.symm pq qr.symm k mx hx kx my hy ky
    intro i
    rw [delta];tauto

theorem fill (ha : Valid a) (hb : Valid b) (hc : Valid c)
    (hd : Valid d) (he : Valid e) (hf : Valid f) (h : Chordless a b c d e f) :
    (∃ x, Valid x ∧ Next x a ∧ Next x c ∧ Next x e) ∨
    (∃ y, Valid y ∧ Next y d ∧ Next y f ∧ Next y b) := by
  obtain ⟨p,u⟩ := axis h.ab
  obtain ⟨q,v⟩ := axis h.bc
  obtain ⟨r,w⟩ := axis h.cd
  obtain ⟨pq,qr,pr⟩ := h.separate u v w
  obtain ⟨x₁,x₂,x₃⟩ := h.corners u v w
  obtain ⟨y₁,y₂,y₃⟩ := h.half.corners (h.opposite u) (h.rot.opposite v)
    (h.rot.rot.opposite w)
  have ok := either_corner pq qr pr
    ⟨_,hc,x₂.off⟩ ⟨_,ha,x₁.off⟩ ⟨_,he,x₃.off⟩
    ⟨_,hf,y₂.off⟩ ⟨_,hd,y₁.off⟩ ⟨_,hb,y₃.off⟩ (h.changes u v w)
  rcases ok with s|s
  · exact .inl ⟨_,s,x₁.step,x₂.step,x₃.step⟩
  · exact .inr ⟨_,s,y₁.step,y₂.step,y₃.step⟩

#print axioms fill
end LabelledSquare.Hex
