/- A continuous singular 2-simplex has zero total around its
   boundary. We exhibit the parametrizing square in barycentric
   coordinates so the three orientations are explicit. -/
import SingularEdge
import Perimeter

noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped unitInterval Simplicial
namespace LabelledSquare.Singular
open LabelledSquare.Dyadic

abbrev Δ₂ := StdSimplex ℝ (Fin 3)

def along (x y : Δ₂) (t : I) : Δ₂ :=
  convexCombPair (R:=ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y

@[simp] theorem along_zero (x y : Δ₂) : along x y 0 = x := by simp [along]
@[simp] theorem along_one (x y : Δ₂) : along x y 1 = y := by simp [along]

theorem along_points (a b : Fin 3) (t : I) :
    along (.single a) (.single b) t = StdSimplex.duple a b
      (unitInterval.nonneg (unitInterval.symm t)) (unitInterval.nonneg t) (by simp) := by
  apply StdSimplex.ext
  simp [along]

def cone (z : I × I) : Δ₂ :=
  along (.single 0) (along (.single 1) (.single 2) z.2) z.1

theorem cone_continuous : Continuous cone := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,cone,along,unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

def edge (i : Fin 3) (t : I) : Δ₂ := StdSimplex.map i.succAbove (StdSimplex.homeomorphI.symm t)

theorem edge_eq (i : Fin 3) (t : I) :
    edge i t=along (StdSimplex.single (i.succAbove 0)) (StdSimplex.single (i.succAbove 1)) t := by
  rw [edge,along_points]
  exact StdSimplex.map_duple (unitInterval.nonneg (unitInterval.symm t))
    (unitInterval.nonneg t) (by simp) (0:Fin 2) 1 i.succAbove

theorem bottom (t : I) : cone (t,0) = edge 2 t := by
  rw [cone,along_zero,edge_eq];rfl

theorem top (t : I) : cone (t,1) = edge 1 t := by
  rw [cone,along_one,edge_eq];rfl

theorem side (t : I) : cone (1,t) = edge 0 t := by
  rw [cone,along_one,edge_eq];rfl

theorem point (t : I) : cone (0,t)=StdSimplex.single 0 := along_zero ..

variable {X A : Type} [PseudoMetricSpace X] [AddCommGroup A] {f : X → X → A}

theorem face_identity (h : Local f) (cell : C(Δ₂,X)) :
    total f (cell ∘ edge 2) + total f (cell ∘ edge 0) = total f (cell ∘ edge 1) := by
  have e := square h (cell.continuous.comp cone_continuous)
  have b : row (cell ∘ cone) 0 = cell ∘ edge 2 := funext fun t => congrArg cell (bottom t)
  have t : row (cell ∘ cone) 1 = cell ∘ edge 1 := funext fun t => congrArg cell (top t)
  have l : col (cell ∘ cone) 0 = fun _ => cell (StdSimplex.single 0) := funext fun t => congrArg cell (point t)
  have r : col (cell ∘ cone) 1 = cell ∘ edge 0 := funext fun t => congrArg cell (side t)
  rw [b,t,l,r,Dyadic.const h,zero_add] at e
  exact e

abbrev sx (X : Type) [TopologicalSpace X] := ss (TopCat.of X)

def curve (cell : sx X _⦋1⦌) : I → X :=
  fun t => (TopCat.of X).toSSetObjEquiv _ cell (StdSimplex.homeomorphI.symm t)

theorem curve_segment (p : C(I,X)) : curve (X:=X) (simplex (X:=TopCat.of X) p) = p := by
  funext t
  rw [curve,simplex,Equiv.apply_symm_apply]
  change p (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t))=p t
  rw [Homeomorph.apply_symm_apply]

theorem triangle_total (h : Local f) (cell : sx X _⦋2⦌) :
    total f (curve ((sx X).δ 2 cell)) + total f (curve ((sx X).δ 0 cell)) =
      total f (curve ((sx X).δ 1 cell)) :=
  face_identity h ((TopCat.of X).toSSetObjEquiv _ cell)

#print axioms triangle_total
end LabelledSquare.Singular
