/- Fix one starting point in each path component. The choices produce
   a right inverse on the image of the first differential for every
   coefficient object at once, functorial in that object. -/
import Scalars

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

def together (X : TopCat.{0}) : Setoid X :=
  ⟨Joined,Joined.refl,fun h => h.symm,fun a b => a.trans b⟩

def cls (x : X) := Quotient.mk (together X) x
def rootPoint (x : X) : X := (cls x).out

def reach (x : X) : Path (rootPoint x) x :=
  Joined.somePath (Quotient.exact (Quotient.out_eq (cls x)))

theorem same_root (p : C(I,X)) : rootPoint (p 0)=rootPoint (p 1) := by
  apply congrArg Quotient.out
  exact Quotient.sound (show Joined (p 0) (p 1) from ⟨⟨p,rfl,rfl⟩⟩)

def access (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : (Ch X A).X 0 ⟶ (Ch X A).X 1 :=
  Limits.Sigma.desc (f:=fun _ : ss X _⦋0⦌ => A)
    (fun u => (ss X).ιChainComplex (simplex (X:=X) (reach (TopCat.toSSetObj₀Equiv u)).toContinuousMap))

@[reassoc] theorem visit (u : ss X _⦋0⦌) (A : AddCommGrpCat.{0}) :
    (ss X).ιChainComplex u ≫ access X A =
      (ss X).ιChainComplex (simplex (X:=X) (reach (TopCat.toSSetObj₀Equiv u)).toContinuousMap) :=
  Limits.Sigma.ι_comp_desc (f:=fun _ : ss X _⦋0⦌ => A)
    (fun v => (ss X).ιChainComplex (simplex (X:=X) (reach (TopCat.toSSetObj₀Equiv v)).toContinuousMap)) u

theorem vertex_access (x : X) :
    vertex (X:=X) x ≫ access X R=segment (X:=X) (reach x).toContinuousMap := by
  rw [vertex,visit,Equiv.apply_symm_apply];rfl

theorem access_boundary (x : X) :
    vertex (X:=X) x ≫ access X R ≫ (Ch X R).d 1 0=
      vertex (X:=X) x - vertex (X:=X) (rootPoint x) := by
  rw [← Category.assoc,vertex_access,boundary]
  change vertex (X:=X) (reach x 1) - vertex (X:=X) (reach x 0)=_
  rw [(reach x).source,(reach x).target]

theorem commute (X : TopCat.{0}) (a : A) :
    (put X a).f 0 ≫ access X A = access X R ≫ (put X a).f 1 := by
  apply SSet.chainComplex_hom_ext
  intro c
  rw [insert_assoc,visit,visit_assoc,insert]

theorem cutZ (X : TopCat.{0}) :
    (Ch X R).d 1 0 ≫ access X R ≫ (Ch X R).d 1 0 = (Ch X R).d 1 0 := by
  apply SSet.chainComplex_hom_ext
  intro c
  let p : C(I,X) :=
    (X.toSSetObjEquiv _ c).comp
      ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩
  have e : simplex (X:=X) p=c := by
    apply (X.toSSetObjEquiv _).injective
    apply ContinuousMap.ext;intro t
    rw [simplex,Equiv.apply_symm_apply]
    change (X.toSSetObjEquiv _ c)
      (Convexity.StdSimplex.homeomorphI.symm (Convexity.StdSimplex.homeomorphI t)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← e]
  change segment (X:=X) p ≫ (K X).d 1 0 ≫ access X R ≫ (K X).d 1 0 =
    segment (X:=X) p ≫ (K X).d 1 0
  rw [← Category.assoc,boundary,Preadditive.sub_comp,access_boundary,access_boundary,same_root p]
  abel

theorem cut (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).d 1 0 ≫ access X A ≫ (Ch X A).d 1 0 = (Ch X A).d 1 0 := by
  apply by_scalars
  intro a
  have t := (put X a).comm 1 0
  rw [(put X a).comm_assoc,← Category.assoc ((put X a).f 0),commute,
    Category.assoc (access X R),t,← Category.assoc (access X R),← Category.assoc,cutZ]

#print axioms cut

end LabelledSquare.Coefficients
