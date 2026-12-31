/- Pairwise direction characters on the full configuration space
   of ordered points in the complex plane. Their pullbacks to square
   motions are the original signed ray counts. -/
import PlaneAngles
import Classification

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Projection
open FourByFour FourByFour.Compression
open Statement Classification Singular Reading Realize
open LabelledSquare.Motion LabelledSquare.Angles

abbrev PointH (n : ℕ) := (integral 1).obj (TopCat.of (Points n))
def centreH (n : ℕ) : SquareH n →+ PointH n := ((integral 1).map (takeCentres n)).hom

variable {n : ℕ} {i j : Fin n}

def difference (e : i≠j) : Sensor (Points n) where
  f := ⟨fun p => p.val i - p.val j,by
    have h : Continuous (fun p : Points n => p.val) := continuous_subtypeVal
    exact (continuous_pi_iff.mp h i).sub (continuous_pi_iff.mp h j)⟩
  nz p := sub_ne_zero.mpr (p.property.ne e)

def winding (e : i≠j) : PointH n →+ ℤ :=
  (Character.onH (difference e).additive).hom

def intoSquares (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (Squares n) :=
  inc n ≫ toSquares n
def intoPoints (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (Points n) :=
  intoSquares n ≫ takeCentres n

variable (o : Origin n) (hn : Allowed n) {w : List Move}

def liftClass (e : play o.home w=some o.home) : R ⟶ SquareH n :=
  classOf o e ≫ (integral 1).map (intoSquares n)

theorem back (e : play o.home w=some o.home) :
    (toValues o hn).symm ⟨o.box e⟩ = liftClass o e (1:ℤ) := by
  rw [liftClass,intoSquares,(integral 1).map_comp]
  rfl

include hn in
theorem rep (x : SquareH n) :
    ∃ w : List Move, ∃ e : play o.home w=some o.home, x = liftClass o e (1:ℤ) := by
  have a (t : Values o) : ∃ w : List Move, ∃ e : play o.home w=some o.home, t=⟨o.box e⟩ := by
    obtain ⟨t⟩ := t
    refine Quotient.inductionOn t ?_
    intro p;exact ⟨p.val,p.property,rfl⟩
  obtain ⟨w,e,h⟩ := a (toValues o hn x)
  exact ⟨w,e,((toValues o hn).symm_apply_apply x).symm.trans
    ((congrArg (toValues o hn).symm h).trans (back o hn e))⟩

theorem code_of_loop (e : play o.home w=some o.home) :
    toValues o hn (liftClass o e (1:ℤ)) = (⟨o.box e⟩ : Values o) := by
  rw [← back o hn e,AddEquiv.apply_symm_apply]

def projected (e : play o.home w=some o.home) : C(I,Points n) :=
  (intoPoints n).hom.comp (gridLoop (onBoard o.good o.size) e).toContinuousMap

theorem projection_count (e : play o.home w=some o.home) (ne : i≠j) :
    (difference ne).num (projected o e) =
      turns (seats o.home o.size i) (seats o.home o.size j) w := by
  let h := onBoard o.good o.size
  have g (r : I) :
      (difference ne).image (projected o e) r = Winding.loop e (h.mem i) (h.mem j) r := by
    exact relative_loop h e i j r
  exact Winding.unique ((agree g _).mp ((difference ne).records _))
    (Winding.closed_lift e (h.mem i) (h.mem j) (h.inj.ne ne))

theorem winding_loop (e : play o.home w=some o.home) (ne : i≠j) :
    winding ne (centreH n (liftClass o e (1:ℤ))) =
      turns (seats o.home o.size i) (seats o.home o.size j) w := by
  let γ := gridLoop (onBoard o.good o.size) e
  have h := γ.source.trans γ.target.symm
  have eval : (liftClass o e ≫ (integral 1).map (takeCentres n)) ≫
      Character.onH (difference ne).additive =
      evalOne ((difference ne).num (projected o e)) := by
    rw [liftClass,Category.assoc (classOf o e),← Functor.map_comp]
    change (classOf o e ≫ (integral 1).map (intoPoints n)) ≫ _ = _
    have g := push_loop (X:=gr n) γ.toContinuousMap h (intoPoints n)
    change (classOf o e ≫ _) = loopClass (X:=TopCat.of (Points n)) (projected o e) _ at g
    exact (congrArg (fun u : R ⟶ PointH n =>
      u ≫ Character.onH (difference ne).additive) g).trans
        (Character.evaluates (difference ne).additive (projected o e) _)
  have t := congrArg (fun u : R ⟶ R => u (1:ℤ)) eval
  exact t.trans ((eval_one _).trans (projection_count o e ne))

#print axioms winding_loop
end LabelledSquare.Projection
