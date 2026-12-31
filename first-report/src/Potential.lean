/- Changing the base paths contributes a coboundary. On a single
   carrier this identity holds even for non-neighbouring corners. -/
import ClassMap

noncomputable section
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Reading Corners Box Hull
variable {n : ℕ} (o : Origin n) (hn : Allowed n)
variable {s t : FourByFour.Board} {w : List Move} {c : DF n} {x y z : V n} {d : D n}

def base (x : V n) := count n o.home (o.approach (Corners.list x))

theorem backwards (e : play o.home w=some t) :
    count n t (undo w) = -count n o.home w := by
  have route : Route n o.home t w := ⟨o.good,o.size,_,List.Perm.refl _,e⟩
  have z : count n o.home (w++undo w) = 0 :=
    respects (defSame (Deform.roundTrip route))
  rw [count_add n e] at z
  exact (neg_eq_of_add_eq_zero_right z).symm

theorem around (g : FourByFour.Motion.Good s) (l : s.length=n)
    (e : play s w=some t) :
    raw o (take o hn s w) = count n o.home (o.approach s)+count n s w-
      count n o.home (o.approach t) := by
  have f := o.toVertex hn g l
  have q := runEnd g l e
  have t' := o.toVertex hn q.1 q.2
  rw [take,o.flux_path hn g l e,Origin.liftCell,raw_box,Origin.circle,
      count_add n ((Spin.play_append f w).trans e),count_add n f,backwards o t',sub_eq_add_neg]

theorem price_single (a : At c x) (b : At c y) (l : play (Corners.list x) (one d x y) = some (Corners.list y)) :
    count n (Corners.list x) (one d x y) = price x y := by
  have r := Winding.play_traces l
  change go (Corners.list x) (num x d.1) (num y d.1) = Corners.list y at r
  simp only [count,one,traceLine,sum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,token,Dart.dst,r,at_code a,at_code b]

theorem axis (a : At c x) (b : At c y) (h : Off d x y) :
    raw o (costAxis o hn d x y) = base o x+price x y-base o y := by
  by_cases e : x=y
  · subst y
    rw [costAxis,ite_eq_left rfl,raw_zero,price_nil a,add_zero,sub_self]
  have m := step_play a b h e
  rw [costAxis,ite_eq_right e,around o hn (good a) (by simp [Corners.list]) m,
      price_single a b m]
  rfl

theorem via_list (a : At c x) (b : At c y) (l : List (D n)) :
    raw o (Box.cost (costAxis o hn) x y l) =
      base o x+price x (atEnd x y l)-base o (atEnd x y l) ∧ At c (atEnd x y l) := by
  induction l generalizing x with
  | nil =>
    rw [atEnd,Box.cost,raw_zero,price_nil a,add_zero,sub_self]
    exact ⟨rfl,a⟩
  | cons d l ih =>
    have g := a.replace b d
    obtain ⟨e,h⟩ := ih g
    rw [atEnd,Box.cost,raw_add,axis o hn a g (put_off _ _ _),e,price_add a g h]
    exact ⟨by abel,h⟩

theorem via_corners (a : At c x) (b : At c y) :
    raw o (connect (costAxis o hn) x y) = base o x + price x y - base o y := by
  have h := (via_list o hn a b Finset.univ.toList).1
  have k : atEnd x y Finset.univ.toList = y := by funext d;rw [end_apply];simp
  rw [k] at h
  exact h

def potential (p : DF n) := base o (nearest p) + Hull.tail p

theorem short_value {p : C(unitInterval,DF n)}
    (h : ∀ t, dist (p 0) (p t)<1/2) :
    Chain.val p = raw o (via o hn (p 0) (p 1)) + potential o (p 1) - potential o (p 0) := by
  have a : At (p 1) (nearest (p 0)) := near ((dist_comm _ _).trans_lt (h 1))
  have b := Corners.self (p 1)
  rw [via,via_corners o hn a b,Hull.short h,potential,potential,price_eq a b]
  abel

#print axioms short_value
end LabelledSquare.Realize
