/- An eight-slide loop, with a prescribed base board. Its image is
   contractible after taking centres, and its integral homology class
   is the order-two element detected by the sixteen-slide argument. -/
import CentreTheorem
import StarWord

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Eight
open FourByFour FourByFour.CrossWord
open Motion Singular Statement

def marker : ACode := fun i d => if d=0 then i%4 else i/4

theorem separated :
    (pairs start).all (fun e => pass marker steps e.1 e.2)=true := by decide +kernel

def tilesLoop := gridLoop Thirteen.board CrossWord.legal
def projected := pointLoop Thirteen.board CrossWord.legal

theorem points_contract :
    projected.Homotopic (Path.refl (gridCentres 13 (home Thirteen.board))) :=
  contract_pairs Thirteen.board CrossWord.legal (by decide +kernel) separated

theorem all_times (r : I) :
    Grid (tilesLoop r).val ∧ Tiles (tilesLoop r).val ∧
    gridCentres 13 (tilesLoop r) = projected r :=
  ⟨(tilesLoop r).property, physical Thirteen.board CrossWord.legal r,rfl⟩

theorem winding_zero (i j : Fin 13) (lt : i < j) (k : ℤ) :
    Count tilesLoop i j k ↔ k=0 := by
  rw [tilesLoop,real_count Thirteen.board CrossWord.legal i j lt.ne k]
  rw [turns_zero (Thirteen.board.mem i) (Thirteen.board.mem j) (Thirteen.increasing lt)]

def gridClass : R ⟶ (integral 1).obj (TopCat.of (DF 13)) :=
  loopClass (X:=TopCat.of (DF 13)) tilesLoop.toContinuousMap
    (tilesLoop.source.trans tilesLoop.target.symm)

def slideClass : R ⟶ (integral 1).obj (TopCat.of (Squares 13)) :=
  gridClass ≫ (integral 1).map (inc 13) ≫ (integral 1).map (toSquares 13)

/-- The square motion has nonzero class even though only two labels move. -/
theorem lives : gridClass ≠ 0 := by
  apply Singular.nontrivial (X:=DF 13) Measurement.local_rule
  intro zero
  have z : Signal.measure (u:=steps) CrossWord.legal = 0 := by
    have h : Dyadic.total (Measurement.increment (n:=13)) tilesLoop =
        Signal.measure (u:=steps) CrossWord.legal :=
      (Measurement.walk_total Thirteen.board Thirteen.list_labels CrossWord.legal).trans
        (Signal.home (u:=steps) CrossWord.legal)
    exact h.symm.trans zero
  let y : Spin.V := fun _ => Spin.Tri.p
  have d := congrArg (fun t : Signal.Value => t.act y 0) z
  change Spin.cube steps y 0=y 0 at d
  rw [negative] at d
  exact (by decide : -Spin.Tri.p ≠ Spin.Tri.p) d

theorem nonzero : slideClass ≠ 0 := by
  have := inclusion_H1 13
  intro h
  apply lives
  apply (cancel_mono ((integral 1).map (inc 13))).mp
  have g := congrArg (fun u : R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) h
  change slideClass ≫ _ = 0 ≫ _ at g
  rw [slideClass,Category.assoc,Category.assoc,← Functor.map_comp,roundtrip,(integral 1).map_id,
    Category.comp_id,Limits.zero_comp] at g
  rw [g,Limits.zero_comp]

theorem dies : slideClass ≫ (integral 1).map (takeCentres 13) = 0 := by
  let c : TopCat.of Seam.RingTime ⟶ TopCat.of (DF 13) := Seam.asMap tilesLoop
  have p : Thirteen.parameterClass ≫ (integral 1).map c = gridClass :=
    push_loop (X:=TopCat.of Seam.RingTime) Seam.time Seam.time_eq c
  have q : Seam.asMap projected = c ≫ gridCentres 13 := Seam.natural tilesLoop (gridCentres 13)
  have t : (integral 1).map c ≫ (integral 1).map (gridCentres 13) = 0 := by
    rw [← Functor.map_comp,← q]
    exact Seam.homology_zero points_contract 1 one_ne_zero
  have er : inc 13 ≫ toSquares 13 ≫ takeCentres 13 = gridCentres 13 ≫ toPoints 13 := rfl
  rw [slideClass,← p,Category.assoc,Category.assoc,Category.assoc,
    ← Functor.map_comp (integral 1) (toSquares 13),← Functor.map_comp (integral 1) (inc 13),
    er,Functor.map_comp,← Category.assoc ((integral 1).map c),t,Limits.zero_comp,Limits.comp_zero]

theorem same_class : slideClass (1:ℤ)=obstruction (1:ℤ) := by
  have p := congrArg (fun m : R ⟶ Projection.PointH 13 => m (1:ℤ)) dies
  exact ((exact_thirteen.2.2.2 _).mp p).resolve_left (fun h => nonzero (Crossing.on_one h))

theorem classification :
    steps.length=8 ∧ play start steps=some start ∧
    slideClass (1:ℤ)≠0 ∧ slideClass (1:ℤ)+slideClass (1:ℤ)=0 ∧
    (∀ x, (integral 1).map (takeCentres 13) x=0 ↔ x=0 ∨ x=slideClass (1:ℤ)) := by
  rw [same_class]
  exact ⟨rfl,CrossWord.legal,exact_thirteen.2⟩

#print axioms points_contract
#print axioms lives
#print axioms classification
end LabelledSquare.Eight
