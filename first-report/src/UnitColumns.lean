/- Every elementary winding column at twelve or thirteen labels has a
   shortest representative of length eight, with the initial arrangement
   chosen for the column. Only the two selected labels move. -/
import LeastSlides
import Dimensions

noncomputable section
namespace LabelledSquare.Shortest
open FourByFour FourByFour.Compression LabelledSquare.Projection
open LabelledSquare.Reading LabelledSquare.Statement
open CategoryTheory

variable {n : ℕ} {w : List Move}

theorem actual (o : Origin n) (e : play o.home w=some o.home) :
    liftClass o e = Shortest.classOf (onBoard o.good o.size) e := by
  rw [liftClass,intoSquares,Functor.map_comp]
  rfl

def column (a b i j : Fin n) : ℤ :=
  if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 1 else 0

def UnitLength (a b : Fin n) (k : ℕ) : Prop :=
  ∃ (o : Origin n) (u : List Move) (e : play o.home u=some o.home),
    u.length=k ∧ ∀ i j (ne : i≠j),
      winding ne (centreH n (liftClass o e (1:ℤ)))=column a b i j

def twist := FourByFour.first ++ FourByFour.first

structure Ready (o : Origin n) (a b : Fin n) : Prop where
  closes : play o.home twist=some o.home
  columns : ∀ i j, i≠j →
    turns (seats o.home o.size i) (seats o.home o.size j) twist=column a b i j

theorem least {a b u v : Fin n} (ab : a≠b) (uv : u≠v)
    {o : Origin n} (h : Ready o u v) : IsLeast {k : ℕ | UnitLength a b k} 8 := by
  constructor
  · let p := Equiv.swap a u
    have pa : p a=u := Equiv.swap_apply_left a u
    have pb : p b≠u := fun e => ab (p.injective (pa.trans e.symm))
    let q := Equiv.swap (p b) v
    let ρ := p.trans q
    have ra : ρ a=u := by
      change q (p a)=u
      rw [pa]
      exact Equiv.swap_apply_of_ne_of_ne pb.symm uv
    have rb : ρ b=v := Equiv.swap_apply_left _ _
    refine ⟨Rename.rotated ρ o,twist,Rename.closes ρ o h.closes,rfl,?_⟩
    intro i j ne
    rw [winding_loop,Rename.row_seats]
    change turns (seats o.home o.size (ρ i)) (seats o.home o.size (ρ j)) twist=_
    rw [h.columns _ _ (ρ.injective.ne ne),←ra,←rb]
    simp only [column,ρ.injective.eq_iff]
  · rintro k ⟨r,u,e,rfl,c⟩
    by_contra! small
    have z : liftClass r e=0 := by
      rw [actual]
      exact vanishes _ (seats_list _ _) _ small
    have g := c a b ab
    rw [z] at g
    change winding ab (centreH n 0)=_ at g
    simp [column] at g

def start12 : Origin 12 :=
  ⟨[0,1,2,3,8,9,10,11,12,13,14,15],
    ⟨by decide +kernel,by decide +kernel⟩,rfl⟩

def start13 : Origin 13 :=
  ⟨start,⟨by decide +kernel,by decide +kernel⟩,rfl⟩

set_option maxHeartbeats 3000000 in
theorem base12 : Ready start12 0 1 :=
  ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem base13 : Ready start13 0 1 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pair12 (a b : Fin 12) (ab : a≠b) : IsLeast {k : ℕ | UnitLength a b k} 8 :=
  least ab (by decide : (0:Fin 12)≠1) base12
theorem pair13 (a b : Fin 13) (ab : a≠b) : IsLeast {k : ℕ | UnitLength a b k} 8 :=
  least ab (by decide : (0:Fin 13)≠1) base13

#print axioms pair12
#print axioms pair13
end LabelledSquare.Shortest
