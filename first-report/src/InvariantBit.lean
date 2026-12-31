/- A relabelled loop at the original set of sites has a different
   ordered starting board. Move it back to the chosen base board.
   In the rank presentation this operation is conjugation. -/
import Relabelling

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Rename
open FourByFour FourByFour.Compression
open Statement Projection Classification Reading Realize Singular
open LabelledSquare.Motion
variable {n : ℕ} {w : List Move} {i j : Fin n}

open FourByFour.Census
variable (o b : Origin n) (hn : Allowed n)

theorem circled (e : play b.home w=some b.home) :
    classOf b e=classOf o (o.circle_closed hn b.good b.size e) := by
  apply (cancel_mono ((K (gr n)).homologyι 1)).mp
  have u := in_chains (onBoard b.good b.size) (seats_list _ _) e
  have a := around o hn b.good b.size e
  rw [take,o.flux_path hn b.good b.size e,Origin.liftCell,raw_box,add_comm,
    add_sub_cancel_right] at a
  exact u.trans (a.symm.trans
    (in_chains (onBoard o.good o.size) (seats_list _ _) (o.circle_closed hn b.good b.size e)).symm)

theorem reroot (ρ : Equiv.Perm (Fin n)) (e : play o.home w=some o.home) :
    onX ρ (liftClass o e (1:ℤ)) =
      liftClass o (o.circle_closed hn (rotated ρ o).good (rotated ρ o).size (closes ρ o e)) (1:ℤ) := by
  have c := with_squares ρ o e
  unfold liftClass at c
  rw [circled o (rotated ρ o) hn (closes ρ o e)] at c
  exact congrArg (fun f : R ⟶ SquareH n => f (1:ℤ)) c

include hn in
theorem product_circle (h : o.home.Perm b.home) (e : play b.home w=some b.home) :
    FourByFour.Motion.product n o.home (o.circle b.home b.home w) =
      FourByFour.Strip.conjug (FourByFour.Motion.product n b.home (undo (o.approach b.home)))
        (FourByFour.Motion.product n o.home w) := by
  have u := o.toVertex hn b.good b.size
  have g : Route n o.home b.home (o.approach b.home) :=
    ⟨o.good,o.size,_,List.Perm.refl _,u⟩
  have v : FourByFour.Motion.product n b.home (undo (o.approach b.home))*FourByFour.Motion.product n o.home (o.approach b.home)=1 :=
    ((g.rev.mul _).symm.trans ((Deform.otherWay g).stable hn))
  unfold Origin.circle FourByFour.Strip.conjug
  rw [(FourByFour.Motion.append ((Spin.play_append u w).trans e) _ n).2,
    (FourByFour.Motion.append u w n).2,FourByFour.Strip.inv_unique v,productNames n h w]

theorem parity_circle (o b : Origin 13) (h : o.home.Perm b.home)
    (e : play b.home w=some b.home) (v : play o.home w=some o.home) :
    FourByFour.Motion.parity o.home (o.circle b.home b.home w) =
      FourByFour.Motion.parity o.home w := by
  unfold FourByFour.Motion.parity FourByFour.Motion.class13 FourByFour.Motion.grade
  rw [product_circle o b Cells.extra h e]
  exact FourByFour.Book.More.signInvariant _ _
    (FourByFour.Motion.pure_path Cells.extra o.good o.size v)

theorem coordination (o : Origin 13) (e : play o.home w=some o.home) :
    (thirteen o (liftClass o e (1:ℤ))).2=bit (FourByFour.Motion.parity o.home w) := by
  change (coordinates13 o (toValues o Cells.extra _)).2=_
  rw [code_of_loop]
  rfl

theorem no_shear (o : Origin 13) (ρ : Equiv.Perm (Fin 13)) (x : SquareH 13) :
    (thirteen o (onX ρ x)).2=(thirteen o x).2 := by
  obtain ⟨w,e,rfl⟩ := rep o Cells.extra x
  rw [reroot o Cells.extra ρ e,coordination,coordination,
    parity_circle o (rotated ρ o) (roster ρ o) (closes ρ o e) e]

#print axioms parity_circle
#print axioms no_shear

end LabelledSquare.Rename
