import Coordinates
import Fields

/-!
# Changing coordinates in homology

Only the domain changes. In particular the group on the right is always
the homology of the ordered configuration space of points in the plane.
-/

noncomputable section
open CategoryTheory
namespace FourByFourQuestion

open LabelledSquare.Statement
open LabelledSquare.AnyGroup

variable (A : Type) [AddCommGroup A]

/-- Change from lower corners to the centres in the question. -/
def shiftH (n : ℕ) : X n A ≃+ H₁ A (SF n) :=
  let f := (homology A).map (axes n).hom
  AddEquiv.ofBijective f.hom
    (ConcreteCategory.bijective_of_isIso f)

theorem square (n : ℕ) (x : X n A) :
    onH₁ A n (shiftH A n x) = (homology A).map (takeCentres n) x := by
  have w := (homology A).map_comp (axes n).hom (inclusion n)
  rw [sameMap] at w
  exact congrArg (fun f : X n A ⟶ Y n A => f x) w.symm

theorem changeDomain (n : ℕ) (y : H₁ A (SF n)) :
    onH₁ A n y = (homology A).map (takeCentres n) ((shiftH A n).symm y) := by
  rw [← square, AddEquiv.apply_symm_apply]

/-- An additive equivalence whose underlying map is the inclusion in degree one. -/
def iso12 : H₁ A (SF 12) ≃+ H₁ A (F 12) :=
  (shiftH A 12).symm.trans
    (AddEquiv.ofBijective _ (show Function.Bijective
      ((homology A).map (takeCentres 12)).hom from bijective12 A))

theorem iso12_value (x : H₁ A (SF 12)) :
    iso12 A x = onH₁ A 12 x := (changeDomain A 12 x).symm

/-- Splitting of the domain at thirteen, for arbitrary coefficients. -/
def split :
    H₁ A (SF 13) ≃+ (H₁ A (F 13) × LabelledSquare.Coefficients.ModTwo A) :=
  (shiftH A 13).symm.trans (decompose13 A)

theorem split_value (x : H₁ A (SF 13)) :
    (split A x).1 = onH₁ A 13 x :=
  (projection A _).trans (changeDomain A 13 x).symm

theorem onto13 : Function.Surjective (onH₁ A 13) := by
  intro y
  refine ⟨(split A).symm (y, 0), ?_⟩
  rw [← split_value, AddEquiv.apply_symm_apply]

theorem injective13 :
    Function.Injective (onH₁ A 13) ↔ ∀ a : A, ∃ b : A, b + b = a := by
  rw [← injective13_iff]
  constructor
  · intro h x y e
    apply (shiftH A 13).injective
    apply h
    rwa [square, square]
  · intro h x y e
    apply (shiftH A 13).symm.injective
    apply h
    rwa [← changeDomain, ← changeDomain]

#print axioms square
#print axioms split_value
#print axioms injective13
end FourByFourQuestion
