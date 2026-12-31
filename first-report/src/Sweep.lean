/- Local exactness after killing the pair meridians. In particular,
   many diagonals may change horizontal order at the same time. -/
import Flip

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

theorem Adj.hold (s : Adj p q i j) (hp : Reg p) {a b : Fin n}
    (h : (p a).re < (p b).re) (u : (q a).re < (q b).re) :
    (move p i j a).re < (move p i j b).re := by
  apply s.kept hp h
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact u.not_ge s.after.le

theorem Adj.chain (s : Adj p q i j) (hp : Reg p) (h : near p q) :
    near p (move p i j) ∧ near (move p i j) q ∧ triangleOK p (move p i j) q := by
  suffices g : ∀ a b, a<b →
      (XS p (move p i j) a b ∨ YS p (move p i j) a b) ∧
      (XS (move p i j) q a b ∨ YS (move p i j) q a b) ∧ inside p (move p i j) q a b from
    ⟨fun a b l => (g a b l).1,fun a b l => (g a b l).2.1,fun a b l => (g a b l).2.2⟩
  intro a b l
  rcases h a b l with (⟨x,y⟩|⟨x,y⟩)|(⟨x,y⟩|⟨x,y⟩)
  · have z := s.hold hp x y
    exact ⟨.inl (.inl ⟨x,z⟩),.inl (.inl ⟨z,y⟩),east,.inl x,.inl z,.inl y⟩
  · have z := s.hold hp x y
    exact ⟨.inl (.inr ⟨x,z⟩),.inl (.inr ⟨z,y⟩),west,.inl x,.inl z,.inl y⟩
  · exact ⟨.inr (.inl ⟨x,x⟩),.inr (.inl ⟨x,y⟩),north,x,x,y⟩
  · exact ⟨.inr (.inr ⟨x,x⟩),.inr (.inr ⟨x,y⟩),south,x,x,y⟩

theorem Adj.only (s : Adj p q i j) (hp : Reg p) {a b : Fin n}
    (l : a<b) (z : (a,b)≠(i,j)) (w : (b,a)≠(i,j)) : XS p (move p i j) a b := by
  rcases lt_or_gt_of_ne (hp.ne l.ne) with x|x
  · exact .inl ⟨x,s.kept hp x z⟩
  · exact .inr ⟨x,s.kept hp x w⟩

variable {A : Type} [AddCommGroup A] {F : Group n →+ A}

theorem Adj.zero (s : Adj p q i j) (hp : Reg p) (h : near p (move p i j))
    (hf : annihilates F) : F (excess p (move p i j))=0 := by
  rcases lt_or_gt_of_ne s.neq with l|l
  · have g : off p (move p i j) i j := by
      intro a b u z
      apply s.only hp u z
      intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact u.not_ge l.le
    exact single_zero hf l g s.before s.flipped hp (hp.moveReg _ _) h
  · have g : off p (move p i j) j i := by
      intro a b u z
      apply s.only hp u
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact u.not_ge l.le
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact z rfl
    rw [reverse hp h,map_neg,
        single_zero hf l g.flip s.flipped s.before (hp.moveReg _ _) hp h.flip,neg_zero]

theorem no_inv (hp : Reg p) (hq : Reg q) (z : ¬(inv p q).Nonempty) : excess p q=0 := by
  have g (a b : Fin n) (h : (p a).re < (p b).re) : (q a).re < (q b).re :=
    (lt_or_gt_of_ne (hq.ne (show a≠b from fun e => h.ne (by rw [e])))).resolve_right
      (fun k => z ⟨(a,b),inversion.mpr ⟨h,k⟩⟩)
  apply vanishes
  intro a b l
  apply XS.cone _ l
  rcases lt_or_gt_of_ne (hp.ne l.ne) with x|x
  · exact .inl ⟨x,g _ _ x⟩
  · exact .inr ⟨x,g _ _ x⟩

theorem sweep {p : Frame n} (hf : annihilates F) (hp : Reg p) (hq : Reg q) (h : near p q) :
    F (excess p q)=0 := by
  by_cases z : (inv p q).Nonempty
  · obtain ⟨a,b,s⟩ := pick hq z
    obtain ⟨m,u,v⟩ := s.chain hp h
    rw [split v,map_add,s.zero hp m hf,zero_add]
    exact sweep hf (hp.moveReg a b) hq u
  · rw [no_inv hp hq z,map_zero]
termination_by (inv p q).card
decreasing_by exact s.fewer hp

#print axioms sweep

end LabelledSquare.Crossing
