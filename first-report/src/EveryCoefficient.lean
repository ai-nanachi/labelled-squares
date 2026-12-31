/- Both centre maps for arbitrary abelian coefficients. -/
import ReadScalars
import CentreTheorem

noncomputable section
open AlgebraicTopology CategoryTheory
open scoped TensorProduct
namespace LabelledSquare.AnyGroup
open Coefficients Statement Classification

def homology (G : Type) [AddCommGroup G] : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of G)
abbrev X (n : ℕ) (G : Type) [AddCommGroup G] := (homology G).obj (TopCat.of (Squares n))
abbrev Y (n : ℕ) (G : Type) [AddCommGroup G] := (homology G).obj (TopCat.of (Points n))
variable (G : Type) [AddCommGroup G]

def source12 : X 12 G ≃+ (Fin 66 → G) := free (X:=TopCat.of (Squares 12)) (AddCommGrpCat.of G) H12
def target12 : Y 12 G ≃+ (Fin 66 → G) := free (X:=TopCat.of (Points 12)) (AddCommGrpCat.of G) plane12
def source13 : X 13 G ≃+ ((Fin 78 → G) × ModTwo G) :=
  mixed (X:=TopCat.of (Squares 13)) (AddCommGrpCat.of G) H13
def target13 : Y 13 G ≃+ (Fin 78 → G) := free (X:=TopCat.of (Points 13)) (AddCommGrpCat.of G) plane13

theorem commute12 (x : X 12 G) :
    target12 G ((homology G).map (takeCentres 12) x)=source12 G x :=
  natural_free (takeCentres 12) (AddCommGrpCat.of G) H12 plane12 normal12 x

theorem commute13 (x : X 13 G) :
    target13 G ((homology G).map (takeCentres 13) x)=(source13 G x).1 :=
  natural_mixed (takeCentres 13) (AddCommGrpCat.of G) H13 plane13 normal13 x

theorem bijective12 : Function.Bijective ((homology G).map (takeCentres 12)) := by
  constructor
  · intro x y e
    apply (source12 G).injective
    rw [← commute12,← commute12,e]
  · intro y
    refine ⟨(source12 G).symm (target12 G y),(target12 G).injective ?_⟩
    rw [commute12,AddEquiv.apply_symm_apply]

def decompose13 : X 13 G ≃+ (Y 13 G × ModTwo G) :=
  (source13 G).trans ((target13 G).symm.prodCongr (AddEquiv.refl _))

set_option maxRecDepth 4096 in
theorem projection (x : X 13 G) :
    (decompose13 G x).1=(homology G).map (takeCentres 13) x := by
  change (target13 G).symm (source13 G x).1=_
  rw [← commute13,AddEquiv.symm_apply_apply]

theorem surjective13 : Function.Surjective ((homology G).map (takeCentres 13)) := by
  intro y
  refine ⟨(decompose13 G).symm (y,0),?_⟩
  rw [← projection,AddEquiv.apply_symm_apply]

def marked (a : G) : X 13 G :=
  weigh (TopCat.of (Squares 13)) (AddCommGrpCat.of G) (obstruction (1:ℤ)) a

theorem mark_integral : H13 (obstruction (1:ℤ))=(0,1) := by
  have z : H13 (obstruction (1:ℤ)) =
      (plane13 (split13 (obstruction (1:ℤ))).1,(split13 (obstruction (1:ℤ))).2) :=
    Prod.ext (plane13.apply_symm_apply _).symm rfl
  rw [z,identifies];simp

theorem mark_coordinates (a : G) : source13 G (marked G a)=(0,cutTwo G a) := by
  have h := mixed_pure (X:=TopCat.of (Squares 13)) (A:=AddCommGrpCat.of G) H13
    (obstruction (1:ℤ)) a
  erw [mark_integral] at h
  simp only [Pi.zero_apply,zero_smul,reduce_one] at h
  exact h

set_option maxRecDepth 4096 in
theorem mark_value (a : G) : decompose13 G (marked G a)=(0,cutTwo G a) := by
  unfold decompose13
  rw [AddEquiv.trans_apply,mark_coordinates]
  exact Prod.ext (map_zero (target13 G).symm) rfl

theorem mark_zero (a : G) : marked G a=0 ↔ ∃ b : G, b+b=a := by
  rw [← cut_zero,← (decompose13 G).injective.eq_iff,mark_value,map_zero]
  exact ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext rfl h⟩

theorem injective13_iff :
    Function.Injective ((homology G).map (takeCentres 13)) ↔ ∀ a : G, ∃ b : G, b+b=a := by
  constructor
  · intro h a
    apply (mark_zero G a).mp
    apply h
    rw [← projection,← projection,mark_value,map_zero];rfl
  · intro h x y e
    let := divisible G h
    apply (decompose13 G).injective
    exact Prod.ext ((projection G x).trans (e.trans (projection G y).symm)) (Subsingleton.elim ..)

/-- Under 1 ↦ g the integral torsion class has last coordinate g mod 2G.
    This coordinate is zero if g belongs to 2G. -/
theorem centre_maps :
    (∃ a : X 12 G ≃+ (Fin 66 → G), ∃ b : Y 12 G ≃+ (Fin 66 → G),
      ∀ x, b ((homology G).map (takeCentres 12) x)=a x) ∧
    (∃ a : X 13 G ≃+ ((Fin 78 → G) × ModTwo G), ∃ b : Y 13 G ≃+ (Fin 78 → G),
      (∀ x, b ((homology G).map (takeCentres 13) x)=(a x).1) ∧
      (∀ g, a (marked G g)=(0,cutTwo G g))) :=
  ⟨⟨source12 G,target12 G,commute12 G⟩,⟨source13 G,target13 G,commute13 G,mark_coordinates G⟩⟩

#print axioms mark_value
#print axioms bijective12
#print axioms injective13_iff
#print axioms centre_maps
end LabelledSquare.AnyGroup
