/- Necessity, not only sufficiency, of the negative scalar test. -/
import Bisect
import Tickets
noncomputable section
open CategoryTheory
namespace FourByFour.Fence
open FourByFour.Spin FourByFour.Schedule FourByFour.Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Classification
open LabelledSquare.Singular

variable {w : Script} {o : Origin 13}

theorem Bad.grid (h : Bad o w) : Reading.classOf o h.loop=Thirteen.inGrid := by
  have y : liftClass o h.loop=Statement.obstruction := by
    apply sub_eq_zero.mp
    apply Crossing.on_one
    change liftClass o h.loop (1:ℤ)-Statement.obstruction (1:ℤ)=0
    exact sub_eq_zero.mpr h.witness
  have j := inclusion_H1 13
  apply (cancel_mono ((integral 1).map (inc 13))).mp
  have g := congrArg (fun u : R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) y
  change liftClass o h.loop ≫ _ = Statement.obstruction ≫ _ at g
  rw [liftClass,intoSquares,Functor.map_comp,Statement.obstruction,Thirteen.inSquares,
    Category.assoc,Category.assoc,Category.assoc,←Functor.map_comp (integral 1) (toSquares 13),
    roundtrip,(integral 1).map_id,Category.comp_id,Category.comp_id] at g
  exact g

theorem Bad.fee (h : Bad o w) : Signal.fee h.loop=Signal.measure (u:=path) legal_closed := by
  let q := gridLoop (onBoard o.good o.size) h.loop
  have z : evalOne (Signal.fee h.loop)=evalOne (Signal.measure (u:=path) legal_closed) := by
    have b := evaluates (X:=DF 13) Measurement.local_rule q.toContinuousMap
        (q.source.trans q.target.symm)
    have t := evaluates (X:=DF 13) Measurement.local_rule Thirteen.tilesLoop.toContinuousMap
        (Thirteen.tilesLoop.source.trans Thirteen.tilesLoop.target.symm)
    have k := congrArg (fun a : R ⟶ HomGrid 13 =>
      a ≫ pairing (X:=DF 13) Measurement.local_rule) h.grid
    refine Eq.trans ?_ (Eq.trans (b.symm.trans (k.trans t)) ?_)
    · exact congrArg evalOne (Measurement.walk_total (onBoard o.good o.size)
        (seats_list _ _) h.loop).symm
    · exact congrArg evalOne Thirteen.value_witness
  exact (eval_one _).symm.trans ((congrArg (fun a : R ⟶ AddCommGrpCat.of Signal.Value =>
    a (1:ℤ)) z).trans (eval_one _))

theorem marker_commutes {a : Script} (p : Spin.Legal a) (y : Spin.V) :
    cube path (spin a y)=spin a (cube path y) := by
  have c : Slots (path++path++path) 4 5 6 := by
    unfold Slots;decide +kernel
  have e : Closed path := legal_closed
  have t := central ((e.append e).append e) c p y
  simp only [spin_app] at t
  exact t

theorem Bad.negative (h : Bad o w) (y : Spin.V) : cube w y 0= -y 0 := by
  have z := h.fee
  have r : Signal.Reach o.home := by
    by_contra a
    unfold Signal.fee at z
    rw [dite_eq_right a] at z
    exact Signal.detected z.symm
  rw [Signal.fee_here r r h.loop] at z
  let a := Signal.access r
  have good : Spin.Legal a := play_legal (Signal.access_ok r)
  have narrow : Spin.Legal (undo a) := play_legal (undo_play (Signal.access_ok r))
  have d := congrArg (fun t : Signal.Value => t.act (spin (undo a) y)) z
  change cube (a++w++undo a) (spin (undo a) y)=cube path (spin (undo a) y) at d
  rw [marker_commutes narrow] at d
  have u := congrArg (spin a) d
  simp only [cube,spin_app,forth good.proper] at u
  rw [show cube w y=cube path y from u]
  exact detect y

theorem Bad.not_neutral (h : Bad o w) (a : neutral w=true) : False := by
  let y : Spin.V := fun _ => Tri.p
  have r := dot_pull (w++w++w) [(0,false)] y
  rw [eq_of_beq a,spin_app,spin_app] at r
  change y 0+Tri.z=(cube w y 0)+Tri.z at r
  rw [h.negative] at r
  exact (by decide : Tri.p+Tri.z≠(-Tri.p)+Tri.z) r

#print axioms Bad.not_neutral
end FourByFour.Fence
