import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The question using actual open squares

This file imports only Mathlib. A point of the domain is an ordered
tuple of centres. Membership uses containment and disjointness of
open subsets of the plane, with no distance test or grid.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
namespace OpenSquares

def box : Set ℂ := {p | 0 ≤ p.re ∧ p.re ≤ 4 ∧ 0 ≤ p.im ∧ p.im ≤ 4}

def tile (z : ℂ) : Set ℂ :=
  {p | |p.re - z.re| < 1/2 ∧ |p.im - z.im| < 1/2}

def Fits {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (∀ i, tile (z i) ⊆ box) ∧
  ∀ i j, i ≠ j → Disjoint (tile (z i)) (tile (z j))

def Asked (n : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  let S := {z : Fin n → ℂ // Fits z}
  let P := {z : Fin n → ℂ // Function.Injective z}
  let H := (singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of A)
  Nonempty (H.obj (TopCat.of S) ≃+ H.obj (TopCat.of P))

end OpenSquares
