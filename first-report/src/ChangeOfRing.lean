/- Naturality of integral homology tensored with an arbitrary
   abelian coefficient group, in singular degree one. -/
import UniversalH1
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

open scoped TensorProduct

def tensor {M N : Type} [AddCommGroup M] [AddCommGroup N] :
    M →+ N →+ (M ⊗[ℤ] N) :=
  AddMonoidHom.mk'
    (fun m => AddMonoidHom.mk' (fun n => m ⊗ₜ[ℤ] n) (TensorProduct.tmul_add m))
    (fun m m' => AddMonoidHom.ext (fun n => TensorProduct.add_tmul m m' n))

def lift {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (f : M →+ N →+ P) : (M ⊗[ℤ] N) →+ P :=
  TensorProduct.liftAddHom f (by
    intro r m n
    rw [map_zsmul,map_zsmul]
    rfl)

def decode (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : (H₁ X R ⊗[ℤ] A) →+ H₁ X A :=
  lift (weigh X A)
def encode (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : H₁ X A →+ (H₁ X R ⊗[ℤ] A) :=
  (extend (X:=X) (A:=A) (D:=AddCommGrpCat.of (H₁ X R ⊗[ℤ] A)) tensor).hom

theorem encode_pure (x : H₁ X R) (a : A) :
    encode X A (weigh X A x a)=x ⊗ₜ[ℤ] a :=
  formula (X:=X) (A:=A) (D:=AddCommGrpCat.of (H₁ X R ⊗[ℤ] A)) tensor x a

theorem decode_pure (x : H₁ X R) (a : A) :
    decode X A (x ⊗ₜ[ℤ] a)=weigh X A x a := rfl

theorem left (z : H₁ X A) : decode X A (encode X A z)=z := by
  have h : (decode X A).comp (encode X A)=AddMonoidHom.id (H₁ X A) := by
    apply ext_value (D:=H₁ X A)
    intro x a
    rw [AddMonoidHom.comp_apply,encode_pure,decode_pure,AddMonoidHom.id_apply]
  exact DFunLike.congr_fun h z

theorem right (u : H₁ X R ⊗[ℤ] A) : encode X A (decode X A u)=u := by
  induction u using TensorProduct.inductionOn with
  | tmul x a => rw [decode_pure,encode_pure]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

def comparison (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : H₁ X A ≃+ (H₁ X R ⊗[ℤ] A) :=
  { (encode X A) with
    invFun := decode X A
    left_inv := left
    right_inv := right }

theorem comparison_naturality (g : X ⟶ Y) (z : H₁ X A) :
    comparison Y A (top g A z)=
      TensorProduct.map ((top g R).hom.toIntLinearMap) (LinearMap.id : A →ₗ[ℤ] A)
        (comparison X A z) := by
  let v := TensorProduct.map ((top g R).hom.toIntLinearMap) (LinearMap.id : A →ₗ[ℤ] A)
  have h : (encode Y A).comp (top g A).hom=v.toAddMonoidHom.comp (encode X A) := by
    apply ext_value (D:=AddCommGrpCat.of (H₁ Y R ⊗[ℤ] A))
    intro x a
    change encode Y A (top g A (weigh X A x a))=v (encode X A (weigh X A x a))
    rw [weigh_nat,encode_pure,encode_pure]
    unfold v
    rw [TensorProduct.map_tmul];rfl
  exact DFunLike.congr_fun h z

#print axioms comparison
#print axioms comparison_naturality

end LabelledSquare.Coefficients
