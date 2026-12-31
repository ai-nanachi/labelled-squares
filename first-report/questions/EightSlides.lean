import Answers
import LeastSlides

/-!
# The short loop, in the same space as the two questions

Sites are numbered 0 to 15 in row order. At time zero the label at
site i is named i. In the ordered tuple we list the occupied sites in
increasing order. A move is an ordered pair (source, destination).
-/

noncomputable section
open CategoryTheory FourByFour
open LabelledSquare hiding SF Board
namespace FourByFourQuestion

/-- A board is recorded in label order. Each step changes just one entry. -/
theorem readWord :
    start = [0,1,2,3,7,8,9,10,11,12,13,14,15] ∧
    CrossWord.steps = [(1,5),(5,6),(9,5),(5,4),(6,5),(5,1),(4,5),(5,9)] ∧
    CrossWord.steps.length = 8 ∧ play start CrossWord.steps = some start :=
  ⟨rfl, rfl, rfl, CrossWord.legal⟩

/-- Embed an arbitrary (possibly moving) discrete configuration. -/
def place (n : ℕ) : TopCat.of (DF n) ⟶ TopCat.of (SF n) :=
  inc n ≫ Statement.toSquares n ≫ (axes n).hom

def base : SF 13 := place 13 (LabelledSquare.Motion.home Thirteen.board)
def eight : Path base base := Eight.tilesLoop.map (place 13).hom.continuous

/-- The class of this actual path, using its endpoints and coefficient one. -/
def star : H₁ ℤ (SF 13) :=
  Singular.loopClass (X := TopCat.of (SF 13)) eight.toContinuousMap
    (eight.source.trans eight.target.symm) (1 : ℤ)

theorem star_eq :
    star = shiftH ℤ 13 (Eight.slideClass (1 : ℤ)) := by
  have natural := Singular.push_loop (X := TopCat.of (DF 13))
    Eight.tilesLoop.toContinuousMap
    (Eight.tilesLoop.source.trans Eight.tilesLoop.target.symm) (place 13)
  change Eight.gridClass ≫ (integral 1).map (place 13) = _ at natural
  rw [place, Functor.map_comp, Functor.map_comp] at natural
  exact (congrArg (fun f : Singular.R ⟶ H₁ ℤ (SF 13) => f (1 : ℤ)) natural).symm

/-- The very same motion contracts after forgetting the exclusion condition. -/
theorem contracts :
    (eight.map (inclusion 13).hom.continuous).Homotopic
      (Path.refl (inclusion 13 base)) := by
  exact Eight.points_contract.map (Statement.toPoints 13).hom

theorem kernel_of_inclusion :
    star ≠ 0 ∧ star + star = 0 ∧
    ∀ x, onH₁ ℤ 13 x = 0 ↔ x = 0 ∨ x = star := by
  obtain ⟨_, _, nz, twice, full⟩ := Eight.classification
  rw [star_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact (map_ne_zero_iff (shiftH ℤ 13) (shiftH ℤ 13).injective).mpr nz
  · exact (map_add (shiftH ℤ 13) _ _).symm.trans
      ((congrArg (shiftH ℤ 13) twice).trans (map_zero _))
  · intro x
    obtain ⟨z, rfl⟩ := (shiftH ℤ 13).surjective x
    rw [square]
    exact (full z).trans (or_congr
      (map_eq_zero_iff (shiftH ℤ 13) (shiftH ℤ 13).injective).symm
      (shiftH ℤ 13).injective.eq_iff.symm)

/-- The homology class of any legal, closed slide word in centre coordinates. -/
def wordClass {n : ℕ} {p : LabelledSquare.Motion.Sites n} {s : FourByFour.Board}
    {w : List Move} (h : LabelledSquare.Motion.OnBoard p s) (e : play s w = some s) :
    H₁ ℤ (SF n) :=
  shiftH ℤ n (Shortest.classOf h e (1 : ℤ))

/-- The minimum runs over *all* initial boards with their labels fixed.
Every shorter loop has zero class, even without assuming zero winding. -/
theorem no_shorter {p : LabelledSquare.Motion.Sites 13} {s : FourByFour.Board}
    {w : List Move} (h : LabelledSquare.Motion.OnBoard p s)
    (full : List.ofFn p = s) (e : play s w = some s) (short : w.length < 8) :
    wordClass h e = 0 := by
  unfold wordClass
  rw [Shortest.vanishes h full e short]
  exact map_zero (shiftH ℤ 13)

/-- The displayed eight moves give the path above. -/
theorem word_is_star :
    wordClass Thirteen.board CrossWord.legal = star := star_eq.symm

#print axioms no_shorter
#print axioms word_is_star
#print axioms readWord
#print axioms star_eq
#print axioms contracts
#print axioms kernel_of_inclusion
end FourByFourQuestion
