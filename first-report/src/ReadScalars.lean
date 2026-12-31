/- Transport a free frame, with or without one binary coordinate,
   from integral coefficients to any abelian group. -/
import BinaryFactor
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

open scoped TensorProduct

variable {T : Type} [AddCommGroup T] {m : ℕ}

def coord (A : AddCommGrpCat.{0}) (f : H₁ X R ≃+ T) :
    H₁ X A ≃+ (T ⊗[ℤ] A) :=
  (comparison X A).trans
    (TensorProduct.congr f.toIntLinearEquiv (LinearEquiv.refl ℤ A)).toAddEquiv

theorem coord_pure (f : H₁ X R ≃+ T) (x : H₁ X R) (a : A) :
    coord A f (weigh X A x a)=f x ⊗ₜ[ℤ] a := by
  change TensorProduct.congr f.toIntLinearEquiv (LinearEquiv.refl ℤ A)
    (encode X A (weigh X A x a))=_
  rw [encode_pure]
  rfl

def collect (m : ℕ) (A : AddCommGrpCat.{0}) :
    ((Fin m → ℤ) ⊗[ℤ] A) ≃+ (Fin m → A) :=
  ((TensorProduct.comm ℤ (Fin m → ℤ) A).trans
    (TensorProduct.piScalarRight ℤ ℤ A (Fin m))).toAddEquiv

def free (A : AddCommGrpCat.{0}) (f : H₁ X R ≃+ (Fin m → ℤ)) :
    H₁ X A ≃+ (Fin m → A) :=
  (coord A f).trans (collect m A)

theorem free_pure (f : H₁ X R ≃+ (Fin m → ℤ)) (x : H₁ X R) (a : A) :
    free A f (weigh X A x a)=fun i => f x i • a := by
  rw [free,AddEquiv.trans_apply,coord_pure]
  rfl

def mixed (A : AddCommGrpCat.{0}) (f : H₁ X R ≃+ ((Fin m → ℤ) × ZMod 2)) :
    H₁ X A ≃+ ((Fin m → A) × ModTwo A) :=
  ((coord A f).trans (TensorProduct.prodLeft ℤ ℤ (Fin m → ℤ) (ZMod 2) A).toAddEquiv).trans
    ((collect m A).prodCongr (reduce A))

theorem mixed_pure (f : H₁ X R ≃+ ((Fin m → ℤ) × ZMod 2))
    (x : H₁ X R) (a : A) :
    mixed A f (weigh X A x a)=
      (fun i => (f x).1 i • a,reduce A ((f x).2 ⊗ₜ[ℤ] a)) := by
  rw [mixed,AddEquiv.trans_apply,AddEquiv.trans_apply,coord_pure]
  rfl

theorem natural_free (g : X ⟶ Y) (A : AddCommGrpCat.{0})
    (f : H₁ X R ≃+ (Fin m → ℤ)) (p : H₁ Y R ≃+ (Fin m → ℤ))
    (e : ∀ x, p (top g R x)=f x) (z : H₁ X A) :
    free A p (top g A z)=free A f z := by
  have q : (free A p).toAddMonoidHom.comp (top g A).hom=(free A f).toAddMonoidHom := by
    apply ext_value (D:=AddCommGrpCat.of (Fin m → A))
    intro x a
    change free A p (top g A (weigh X A x a))=free A f (weigh X A x a)
    rw [weigh_nat,free_pure,free_pure,e]
  exact DFunLike.congr_fun q z

theorem natural_mixed (g : X ⟶ Y) (A : AddCommGrpCat.{0})
    (f : H₁ X R ≃+ ((Fin m → ℤ) × ZMod 2)) (p : H₁ Y R ≃+ (Fin m → ℤ))
    (e : ∀ x, p (top g R x)=(f x).1) (z : H₁ X A) :
    free A p (top g A z)=(mixed A f z).1 := by
  let u := (AddMonoidHom.fst (Fin m → A) (ModTwo A)).comp (mixed A f).toAddMonoidHom
  have q : (free A p).toAddMonoidHom.comp (top g A).hom=u := by
    apply ext_value (D:=AddCommGrpCat.of (Fin m → A))
    intro x a
    change free A p (top g A (weigh X A x a))=(mixed A f (weigh X A x a)).1
    rw [weigh_nat,free_pure,mixed_pure,e]
  exact DFunLike.congr_fun q z

#print axioms natural_free
#print axioms natural_mixed

end LabelledSquare.Coefficients
