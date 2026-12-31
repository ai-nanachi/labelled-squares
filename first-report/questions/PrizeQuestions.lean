import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The two questions, before any puzzle lemmas

Read this file on its own.  Its imports are all from Mathlib.
The coordinates are the centres on slide 10 of N. Wawrykow's
*The 15 Puzzle and homological stability in the space direction*.
The two lines on slide 60 leave the coefficient group implicit.
Here it is an argument, so that ℤ and ℚ can be compared.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
namespace FourByFourQuestion

/-- Labelled centres of open unit squares in the closed box [0,4]².
The pair condition includes equality. Both spaces carry the subspace
topology from the same ordered power of the complex plane. -/
abbrev SF (n : ℕ) :=
  {z : Fin n → ℂ //
    (∀ i, (1:ℝ)/2 ≤ (z i).re ∧ (z i).re ≤ 4 - 1/2 ∧
          (1:ℝ)/2 ≤ (z i).im ∧ (z i).im ≤ 4 - 1/2) ∧
    ∀ i j, i ≠ j →
      1 ≤ max |(z i).re - (z j).re| |(z i).im - (z j).im|}

/-- Ordered distinct points in the entire plane. -/
abbrev F (n : ℕ) := {z : Fin n → ℂ // Function.Injective z}

/-- Forget the size constraint. The coordinates do not move. -/
def inclusion (n : ℕ) : TopCat.of (SF n) ⟶ TopCat.of (F n) :=
  TopCat.ofHom ⟨fun z => ⟨z.val, by
    intro i j eq
    by_contra ne
    have h := z.property.2 i j ne
    simp [eq] at h
    exact (not_le_of_gt zero_lt_one) h⟩, continuous_subtypeVal.subtype_mk _⟩

variable (A : Type) [AddCommGroup A]

/-- First singular homology with coefficient group A. -/
abbrev H₁ (X : Type) [TopologicalSpace X] :=
  ((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of A)).obj (TopCat.of X)

/-- The two abstract group comparisons on the last slide. -/
def Q12 : Prop := Nonempty (H₁ A (SF 12) ≃+ H₁ A (F 12))
def Q13 : Prop := Nonempty (H₁ A (SF 13) ≃+ H₁ A (F 13))

/-- A separate question asks about the specific induced homomorphism. -/
abbrev onH₁ (n : ℕ) : H₁ A (SF n) ⟶ H₁ A (F n) :=
  ((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of A)).map (inclusion n)

end FourByFourQuestion
