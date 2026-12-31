/- The singular 1-simplex of a path, over the integers. Its class
   is represented as a morphism from the coefficient group, evaluated
   before and after maps using the canonical homology inclusion. -/
import CircleMap
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped unitInterval Simplicial
namespace LabelledSquare.Singular

abbrev R := AddCommGrpCat.of ℤ
abbrev ss (X : TopCat.{0}) := TopCat.toSSet.obj X
abbrev K (X : TopCat.{0}) := (ss X).chainComplex R
abbrev H (X : TopCat.{0}) := (K X).homology 1

variable {X Y : TopCat.{0}}

/-- The convention is vertex 0 at time 0 and vertex 1 at time 1. -/
def simplex (f : C(I,X)) : ss X _⦋1⦌ :=
  (X.toSSetObjEquiv _).symm (f.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩)

def segment (f : C(I,X)) : R ⟶ (K X).X 1 := (ss X).ιChainComplex (simplex f)

def vertex (x : X) : R ⟶ (K X).X 0 :=
  (ss X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)

theorem end_face (f : C(I,X)) (i : Fin 2) :
    (ss X).δ i (simplex f) = TopCat.toSSetObj₀Equiv.symm (f (if i=0 then 1 else 0)) := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro u
  have e : u = StdSimplex.single 0 := Subsingleton.elim _ _
  rw [e,TopCat.toSSetObjEquiv_δ_apply,StdSimplex.map_single]
  rw [simplex,Equiv.apply_symm_apply]
  change f (StdSimplex.homeomorphI (StdSimplex.single (i.succAbove 0))) = _
  have e0 : StdSimplex.homeomorphI (StdSimplex.single 0) = 0 :=
    StdSimplex.homeomorphI.toEquiv.eq_symm_apply.mp StdSimplex.homeomorphI_symm_zero.symm
  have e1 : StdSimplex.homeomorphI (StdSimplex.single 1) = 1 :=
    StdSimplex.homeomorphI.toEquiv.eq_symm_apply.mp StdSimplex.homeomorphI_symm_one.symm
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [show (0:Fin 2).succAbove 0 = 1 by rfl,e1];rfl
  · rw [show (1:Fin 2).succAbove 0 = 0 by rfl,e0];rfl

theorem boundary (f : C(I,X)) :
    segment f ≫ (K X).d 1 0 = vertex (X:=X) (f 1) - vertex (X:=X) (f 0) := by
  unfold segment K
  rw [SSet.ιChainComplex_d (n:=0),Fin.sum_univ_two]
  simp [end_face,vertex,sub_eq_add_neg]

theorem cycle (f : C(I,X)) (e : f 0=f 1) : segment f ≫ (K X).d 1 0=0 := by
  rw [boundary,e,sub_self]

def loopClass (f : C(I,X)) (e : f 0=f 1) : R ⟶ H X :=
  (K X).liftCycles (segment f) 0 (by simp) (cycle f e) ≫ (K X).homologyπ 1

@[reassoc]
theorem loop_rep (f : C(I,X)) (e : f 0=f 1) :
    loopClass f e ≫ (K X).homologyι 1 = segment f ≫ (K X).pOpcycles 1 := by
  rw [loopClass,Category.assoc,HomologicalComplex.homology_π_ι,
    HomologicalComplex.liftCycles_i_assoc]

@[reassoc]
theorem push_segment (f : C(I,X)) (g : X ⟶ Y) :
    segment f ≫ (SSet.chainComplexMap (TopCat.toSSet.map g) R).f 1 =
    segment (g.hom.comp f) := by
  unfold segment
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem push_loop (f : C(I,X)) (e : f 0=f 1) (g : X ⟶ Y) :
    loopClass f e ≫ (integral 1).map g =
      loopClass (g.hom.comp f) (congrArg g e) := by
  apply (cancel_mono ((K Y).homologyι 1)).mp
  change (loopClass f e ≫ HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map g) R) 1) ≫ _ = _
  rw [Category.assoc,HomologicalComplex.homologyι_naturality,loop_rep_assoc,
    HomologicalComplex.p_opcyclesMap,loop_rep,push_segment_assoc]

#print axioms loop_rep
#print axioms push_loop
end LabelledSquare.Singular


namespace LabelledSquare.Thirteen
open Seam Singular

def parameterClass : R ⟶ (integral 1).obj (TopCat.of RingTime) :=
  loopClass (X:=TopCat.of RingTime) time time_eq

/-- The actual one-simplex traversing the original labelled grid loop. -/
def inGrid : R ⟶ (integral 1).obj (TopCat.of (DF 13)) :=
  loopClass (X:=TopCat.of (DF 13)) tilesLoop.toContinuousMap
    (tilesLoop.source.trans tilesLoop.target.symm)

def inSquares : R ⟶ (integral 1).obj (TopCat.of (SF 13)) := inGrid ≫ (integral 1).map (inc 13)

theorem parametrizes : parameterClass ≫ (integral 1).map circuit = inGrid := by
  exact push_loop (X:=TopCat.of RingTime) time time_eq circuit

theorem same_nonzero : inSquares ≠ 0 ↔ inGrid ≠ 0 := by
  have := inclusion_H1 13
  unfold inSquares
  constructor
  · intro h e; exact h (by rw [e,Limits.zero_comp])
  · intro h e
    apply h
    apply (cancel_mono ((integral 1).map (inc 13))).mp
    rw [e,Limits.zero_comp]

theorem project_cycle :
    inSquares ≫ (integral 1).map (centres 13) = 0 := by
  rw [inSquares,← parametrizes,Category.assoc,Category.assoc,← Functor.map_comp,
    ← Functor.map_comp]
  have h : (integral 1).map (circuit ≫ inc 13 ≫ centres 13) = 0 := by
    rw [← Category.assoc,Functor.map_comp]
    exact killed_square
  rw [h,Limits.comp_zero]

theorem obstruction_of_nonzero (h : inGrid ≠ 0) :
    ¬ Mono ((integral 1).map (centres 13)) := by
  intro m
  apply same_nonzero.mpr h
  apply (cancel_mono ((integral 1).map (centres 13))).mp
  rw [project_cycle,Limits.zero_comp]

#print axioms project_cycle
#print axioms obstruction_of_nonzero
end LabelledSquare.Thirteen
