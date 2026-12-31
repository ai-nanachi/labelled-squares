/- Reducing a comparison cycle. The intermediate start is allowed to
   move. Each successful elementary rewrite preserves the obstruction. -/
import TestSign
noncomputable section
open CategoryTheory
namespace FourByFour.Fence
open Schedule Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Realize
variable {o : Origin 13} {p q w : Script} {m : Move}

theorem delete_pair {s t : FourByFour.Board} (g : FourByFour.Motion.Good s) (sz : s.length=13)
    (e : play s (m::q)=some t) (b : Schedule.back m q=true) :
    play s (cutBack m q)=some t ∧
    Realize.count 13 s (m::q)=Realize.count 13 s (cutBack m q) := by
  induction q generalizing s with
  | nil => contradiction
  | cons a r ih =>
    rw [cutBack]
    split
    · rename_i h
      subst a
      obtain ⟨x,y⟩ := m
      obtain ⟨l,u⟩ := unstep g sz e
      obtain ⟨_,v⟩ := unstep l.valid l.size' u
      change play (go (go s x y) y x) r=some t at v
      rw [l.undo] at v
      refine ⟨v,?_⟩
      rw [opposite,cost_cons,cost_cons,l.undo,←add_assoc,
          LabelledSquare.Hull.price_cancel (code_valid g sz) (code_valid l.valid l.size')
            (next_play l),zero_add]
    · rename_i k
      rw [Schedule.back,Bool.or_eq_true,beq_iff_eq] at b
      obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp (b.resolve_left k)
      obtain ⟨h,c⟩ := exchange g sz e d
      obtain ⟨x,y⟩ := a
      obtain ⟨v,r'⟩ := unstep g sz h
      obtain ⟨j,f⟩ := ih v.valid v.size' r' z
      refine ⟨(runStep v _).trans j,?_⟩
      rw [c,cost_cons,f,cost_cons]

def Marked (w : Script) := ∃ o : Origin 13, Bad o w

theorem Marked.cut (h : Marked (p++q)) : Marked (q++p) := by
  obtain ⟨a,z⟩ := h
  obtain ⟨r,u,v⟩ := splitPlay z.loop
  obtain ⟨g,k⟩ := runEnd a.good a.size u
  let b : Origin 13 := ⟨r,g,k⟩
  have y : play b.home (q++p)=some b.home := (Spin.play_append v p).trans u
  have co : Reading.classOf b y=Reading.classOf a z.loop := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    refine (in_chains (onBoard b.good b.size) (seats_list _ _) y).trans
      (Eq.trans ?_ (in_chains (onBoard a.good a.size) (seats_list _ _) z.loop).symm)
    change Realize.count 13 r (q++p)=Realize.count 13 a.home (p++q)
    rw [Realize.count_add 13 v,Realize.count_add 13 u,add_comm]
  refine ⟨b,y,Eq.trans ?_ z.witness⟩
  rw [liftClass,liftClass,co]

theorem Bad.rev (z : Bad o w) : Bad o (undo w) := by
  have y := undo_play z.loop
  have co : Reading.classOf o y = -Reading.classOf o z.loop := by
    apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
    erw [Preadditive.neg_comp]
    refine (in_chains (onBoard o.good o.size) (seats_list _ _) y).trans ?_
    exact (undo_sum o.good o.size z.loop).trans
      (congrArg Neg.neg (in_chains (onBoard o.good o.size) (seats_list _ _) z.loop).symm)
  have a : liftClass o y= -liftClass o z.loop := by
    rw [liftClass,liftClass,co,Preadditive.neg_comp]
  have d : liftClass o y (1:ℤ)= -liftClass o z.loop (1:ℤ) := by rw [a];rfl
  refine ⟨y,?_⟩
  rw [d,z.witness]
  exact neg_eq_of_add_eq_zero_right exact_thirteen.2.2.1

theorem Marked.flip (z : Marked w) (g : Bool) :
    Marked (ren (isoSite g) w) := by
  obtain ⟨a,b⟩ := z
  refine ⟨changeBoard g a,image_closed g a b.loop,?_⟩
  rw [← mapped_class]
  change (integral 1).map (onSquares g 13) (liftClass a b.loop (1:ℤ))=_
  rw [b.witness];exact fixes g

theorem Marked.roll (z : Marked w) (i : Nat) : Marked (Fence.roll w i) :=
  Marked.cut (by rw [List.take_append_drop];exact z)

theorem Marked.prune (z : Marked w) : Marked (Fence.prune w) := by
  cases w with
  | nil => exact z
  | cons m w =>
    rw [Fence.prune]
    split
    · rename_i k
      obtain ⟨a,h⟩ := z
      obtain ⟨l,r⟩ := delete_pair a.good a.size h.loop k
      exact ⟨a,h.same l r⟩
    · exact z

theorem Marked.thin (h : Marked w) (q : List Nat) : Marked (Fence.thin w q) := by
  induction q generalizing w with
  | nil => exact h
  | cons i q ih => exact ih (h.roll i).prune

theorem Marked.act (h : Marked w) (q : List Bool) : Marked (Fence.act w q) := by
  induction q generalizing w with
  | nil => exact h
  | cons i q ih => exact ih (h.flip i)

#print axioms Marked.thin
end FourByFour.Fence
