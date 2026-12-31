/- Change of coefficients through the actual simplicial chain functor.
   All coefficient groups are objects of AddCommGrpCat in universe 0. -/
import Characters

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

abbrev Ch (X : TopCat.{0}) (A : AddCommGrpCat.{0}) := (ss X).chainComplex A
abbrev H₁ (X : TopCat.{0}) (A : AddCommGrpCat.{0}) := (Ch X A).homology 1

def scale (X : TopCat.{0}) (f : A ⟶ B) : Ch X A ⟶ Ch X B :=
  ((SSet.chainComplexFunctor AddCommGrpCat).map f).app (ss X)
def put (X : TopCat.{0}) (a : A) : Ch X R ⟶ Ch X A :=
  scale X (evalOne a)
def unitMap (X : TopCat.{0}) (a : A) : H₁ X R ⟶ H₁ X A :=
  homologyMap (put X a) 1

@[reassoc] theorem coef {k : ℕ} (c : ss X _⦋k⦌) (f : A ⟶ B) :
    (ss X).ιChainComplex c ≫ (scale X f).f k = f ≫ (ss X).ιChainComplex c := by
  change Limits.Sigma.ι (fun _ : ss X _⦋k⦌ => A) c ≫
    Limits.Sigma.map (g:=fun _ : ss X _⦋k⦌ => A)
      (f:=fun _ : ss X _⦋k⦌ => B) (fun _ => f) = _
  rw [Limits.Sigma.ι_map]
  rfl

@[reassoc] theorem insert {k : ℕ} (c : ss X _⦋k⦌) (a : A) :
    (ss X).ιChainComplex c ≫ (put X a).f k = evalOne a ≫ (ss X).ιChainComplex c :=
  coef _ _

theorem spread (X : TopCat.{0}) (a b : A) : put X (a+b)=put X a+put X b := by
  ext k : 1
  apply SSet.chainComplex_hom_ext
  intro c
  rw [HomologicalComplex.add_f_apply,Preadditive.comp_add,insert,insert,insert,
    eval_add,Preadditive.add_comp]

theorem unit_add (X : TopCat.{0}) (a b : A) :
    unitMap X (a+b)=unitMap X a+unitMap X b := by
  rw [unitMap,spread,homologyMap_add];rfl

/-- Vanishing on the images of all integral simplices is sufficient. -/
theorem by_scalars {k : ℕ} {r s : (Ch X A).X k ⟶ D}
    (h : ∀ a : A, (put X a).f k ≫ r=(put X a).f k ≫ s) : r=s := by
  apply SSet.chainComplex_hom_ext
  intro c
  apply AddCommGrpCat.ext
  intro a
  have e := congrArg (fun u : (Ch X R).X k ⟶ D => (ss X).ιChainComplex c ≫ u) (h a)
  rw [insert_assoc,insert_assoc] at e
  have z := congrArg (fun g : R ⟶ D => g (1:ℤ)) e
  change ((ss X).ιChainComplex c ≫ r) (evalOne a (1:ℤ)) =
    ((ss X).ιChainComplex c ≫ s) (evalOne a (1:ℤ)) at z
  rw [eval_one] at z
  exact z

def top (g : X ⟶ Y) (A : AddCommGrpCat.{0}) : H₁ X A ⟶ H₁ Y A :=
  homologyMap (SSet.chainComplexMap (TopCat.toSSet.map g) A) 1

theorem natural (g : X ⟶ Y) (a : A) :
    unitMap X a ≫ top g A = top g R ≫ unitMap Y a := by
  have e : put X a ≫ SSet.chainComplexMap (TopCat.toSSet.map g) A =
      SSet.chainComplexMap (TopCat.toSSet.map g) R ≫ put Y a :=
    (((SSet.chainComplexFunctor AddCommGrpCat).map (evalOne a)).naturality
      (TopCat.toSSet.map g)).symm
  rw [top,top,unitMap,unitMap,← homologyMap_comp,← homologyMap_comp,e]

def weigh (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : H₁ X R →+ A →+ H₁ X A :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun a => unitMap X a x) (fun a b => by rw [unit_add];rfl))
    (fun x y => AddMonoidHom.ext fun a => map_add (unitMap X a).hom x y)

theorem weigh_nat (g : X ⟶ Y) (x : H₁ X R) (a : A) :
    top g A (weigh X A x a)=weigh Y A (top g R x) a :=
  congrArg (fun v : H₁ X R ⟶ H₁ Y A => v x) (natural g a)

#print axioms by_scalars
#print axioms weigh_nat

end LabelledSquare.Coefficients
