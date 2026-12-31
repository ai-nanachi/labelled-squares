/- Every bilinear homological value on integral classes and
   coefficients extends uniquely to homology with those coefficients.
   This is the universal property of the tensor product in degree one. -/
import NormalCycle

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

theorem scalar_ext {u v : R ⟶ D} (h : u (1:ℤ)=v (1:ℤ)) : u=v := by
  apply AddCommGrpCat.ext
  intro k
  change u.hom k=v.hom k
  have z : (k:ℤ) • (1:R) = k := by
    change (k:ℤ) • (1:ℤ) = (k:ℤ)
    simp
  rw [← z,map_zsmul,map_zsmul]
  exact congrArg (fun t : D => (k:ℤ) • t) h

variable (φ : H₁ X R →+ A →+ D)

def column (a : A) : H₁ X R ⟶ D := AddCommGrpCat.ofHom (φ.flip a)
def assemble : (Ch X A).X 1 ⟶ D :=
  Limits.Sigma.desc (f:=fun _ : ss X _⦋1⦌ => A) (fun v =>
    AddCommGrpCat.ofHom (φ (((ss X).ιChainComplex v ≫ read X R) (1:ℤ))))

theorem assemble_on (v : ss X _⦋1⦌) :
    (ss X).ιChainComplex v ≫ assemble φ =
      AddCommGrpCat.ofHom (φ (((ss X).ιChainComplex v ≫ read X R) (1:ℤ))) :=
  Limits.Sigma.ι_comp_desc (f:=fun _ : ss X _⦋1⦌ => A)
    (fun u => AddCommGrpCat.ofHom (φ (((ss X).ιChainComplex u ≫ read X R) (1:ℤ)))) v

theorem coefficients (a : A) :
    (put X a).f 1 ≫ assemble φ = read X R ≫ column φ a := by
  apply SSet.chainComplex_hom_ext
  intro v
  rw [insert_assoc,assemble_on]
  apply scalar_ext
  change φ (((ss X).ιChainComplex v ≫ read X R) (1:ℤ)) (evalOne a (1:ℤ)) =
    φ (((ss X).ιChainComplex v ≫ read X R) (1:ℤ)) a
  rw [eval_one]

theorem assembled_boundary : (Ch X A).d 2 1 ≫ assemble φ=0 := by
  apply by_scalars
  intro a
  rw [(put X a).comm_assoc,coefficients,kills_assoc,Limits.zero_comp,Limits.comp_zero]

def extend : H₁ X A ⟶ D :=
  (Ch X A).homologyι 1 ≫
    (Ch X A).descOpcycles (assemble φ) 2 (by simp) (assembled_boundary φ)

theorem extend_scalar (a : A) : unitMap X a ≫ extend φ=column φ a := by
  apply (cancel_epi ((Ch X R).homologyπ 1)).mp
  rw [unitMap,homologyπ_naturality_assoc,extend,homology_π_ι_assoc,
    p_descOpcycles,cyclesMap_i_assoc,coefficients,unchanged_assoc]

theorem formula (x : H₁ X R) (a : A) :
    extend φ (weigh X A x a)=φ x a :=
  congrArg (fun u : H₁ X R ⟶ D => u x) (extend_scalar φ a)

theorem universal :
    ∃! f : H₁ X A ⟶ D, ∀ x : H₁ X R, ∀ a : A, f (weigh X A x a) = φ x a := by
  refine ⟨extend φ,formula φ,?_⟩
  intro g h
  apply ext_H
  intro a
  apply AddCommGrpCat.ext
  intro x
  exact (h x a).trans (formula φ x a).symm

theorem ext_value {f g : H₁ X A →+ D}
    (h : ∀ x : H₁ X R, ∀ a : A, f (weigh X A x a)=g (weigh X A x a)) : f=g := by
  have e : AddCommGrpCat.ofHom f=AddCommGrpCat.ofHom g := by
    apply ext_H
    intro a
    exact AddCommGrpCat.ext (fun x => h x a)
  exact congrArg AddCommGrpCat.Hom.hom e

#print axioms universal
#print axioms ext_value

end LabelledSquare.Coefficients
