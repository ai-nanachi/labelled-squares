/- The field action is induced by changing each simplex coefficient
   by multiplication. It does not rely on the coordinate count. -/
import AllCentres
import Mathlib.Algebra.Module.Hom

noncomputable section
open AlgebraicTopology CategoryTheory
open HomologicalComplex
namespace LabelledSquare.FieldCase
open Coefficients
variable {k : Type} [Field k] {T S : TopCat.{0}}

abbrev V (k : Type) [Field k] (T : TopCat.{0}) := H₁ T (AddCommGrpCat.of k)

def times (c : k) : AddCommGrpCat.of k ⟶ AddCommGrpCat.of k :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => c*x) (mul_add c))

def act (T : TopCat.{0}) (c : k) : V k T →+ V k T :=
  (homologyMap (scale T (times c)) 1).hom

abbrev single (T : TopCat.{0}) (k : Type) [Field k] :=
  weigh T (AddCommGrpCat.of k)

theorem act_single (x : H₁ T Singular.R) (c a : k) :
    act T c (single T k x a)=single T k x (c*a) := by
  have e : Singular.evalOne a ≫ times c=Singular.evalOne (c*a) := by
    apply scalar_ext
    change c * (Singular.evalOne a (1:ℤ))=Singular.evalOne (c*a) (1:ℤ)
    rw [Singular.eval_one,Singular.eval_one]
  have r : put T (A:=AddCommGrpCat.of k) a ≫ scale T (times c) =
      put T (A:=AddCommGrpCat.of k) (c*a) := by
    ext j : 1
    apply SSet.chainComplex_hom_ext
    intro v
    rw [HomologicalComplex.comp_f,insert_assoc,coef,← Category.assoc,e,insert]
  have w : unitMap T (A:=AddCommGrpCat.of k) a ≫ homologyMap (scale T (times c)) 1 =
      unitMap T (A:=AddCommGrpCat.of k) (c*a) := by
    rw [unitMap,unitMap,← homologyMap_comp,r]
  exact congrArg (fun u : H₁ T Singular.R ⟶ V k T => u x) w

theorem hom_test {D : Type} [AddCommGroup D] {f g : V k T →+ D}
    (h : ∀ x : H₁ T Singular.R, ∀ a : k, f (single T k x a)=g (single T k x a)) :
    f=g :=
  ext_value (A:=AddCommGrpCat.of k) (D:=AddCommGrpCat.of D) (X:=T) h

def representation (k : Type) [Field k] (T : TopCat.{0}) :
    k →+* AddMonoid.End (V k T) where
  toFun := act T
  map_zero' := by
    apply hom_test
    intro x a
    change act T 0 (single T k x a)=0
    rw [act_single,zero_mul,map_zero]
  map_one' := by
    apply hom_test
    intro x a
    change act T 1 (single T k x a)=single T k x a
    rw [act_single,one_mul]
  map_add' c d := by
    apply hom_test
    intro x a
    change act T (c+d) (single T k x a) =
      act T c (single T k x a)+act T d (single T k x a)
    rw [act_single,act_single,act_single,add_mul,map_add]
  map_mul' c d := by
    apply hom_test
    intro x a
    change act T (c*d) (single T k x a)=act T c (act T d (single T k x a))
    rw [act_single,act_single,act_single,mul_assoc]

scoped instance fieldModule (k : Type) [Field k] (T : TopCat.{0}) :
    Module k (V k T) := Module.compHom _ (representation k T)

theorem actual_smul (c : k) (x : V k T) :
    c • x = ((singularHomologyFunctor AddCommGrpCat 1).map (times c)).app T x := rfl

theorem scalar_single (x : H₁ T Singular.R) (c a : k) :
    c • single T k x a=single T k x (c*a) := act_single x c a

theorem lift_linear {M : Type} [AddCommGroup M] [Module k M]
    (f : V k T →+ M) (h : ∀ x : H₁ T Singular.R, ∀ c a : k,
      f (single T k x (c*a))=c • f (single T k x a)) (c : k) (x : V k T) :
    f (c • x)=c • f x := by
  let m : M →+ M := AddMonoidHom.mk' (fun y => c • y) (smul_add c)
  have q : f.comp (act T c)=m.comp f := by
    apply hom_test
    intro y a
    exact (congrArg f (act_single y c a)).trans (h y c a)
  exact DFunLike.congr_fun q x

def induced (k : Type) [Field k] (g : T ⟶ S) : V k T →ₗ[k] V k S :=
  { (top g (AddCommGrpCat.of k)).hom with
    map_smul' := by
      intro c x
      refine lift_linear (top g (AddCommGrpCat.of k)).hom ?_ c x
      intro y r a
      change top g (AddCommGrpCat.of k) (single T k y (r*a)) =
        r • top g (AddCommGrpCat.of k) (single T k y a)
      rw [single,weigh_nat,weigh_nat]
      exact (scalar_single _ _ _).symm }

#print axioms actual_smul
#print axioms scalar_single
end LabelledSquare.FieldCase
