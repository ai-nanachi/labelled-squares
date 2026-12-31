/- A scalar with zero triangle defect descends to actual first
   singular homology. No regularity of the scalar on path space
   is required. -/
import ChainValue

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval Simplicial
namespace LabelledSquare.Character
open Singular Chain
variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

def cocycle (F : C(I,X) → A) : Prop :=
  ∀ c : C(Δ₂,X), F (edgeMap c 2)+F (edgeMap c 0)=F (edgeMap c 1)

def interval (c : sx X _⦋1⦌) : C(I,X) :=
  ((TopCat.of X).toSSetObjEquiv _ c).comp
    ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩

def edgeValue (F : C(I,X) → A) : (K (TopCat.of X)).X 1 ⟶ AddCommGrpCat.of A :=
  Limits.Sigma.desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun c => evalOne (F (interval c)))

theorem onCell (F : C(I,X) → A) (c : sx X _⦋1⦌) :
    (sx X).ιChainComplex c ≫ edgeValue F = evalOne (F (interval c)) :=
  Limits.Sigma.ι_comp_desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun u => evalOne (F (interval u))) c

variable {F : C(I,X) → A}

theorem boundary_zero (h : cocycle F) : (K (TopCat.of X)).d 2 1 ≫ edgeValue F = 0 := by
  apply SSet.chainComplex_hom_ext
  intro c
  rw [← Category.assoc,SSet.ιChainComplex_d (n:=1),Fin.sum_univ_three]
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,onCell,Limits.comp_zero]
  norm_num
  have e : F (interval ((sx X).δ 2 c)) + F (interval ((sx X).δ 0 c)) =
      F (interval ((sx X).δ 1 c)) :=
    h ((TopCat.of X).toSSetObjEquiv _ c)
  rw [← e,eval_add];abel

def onQuotient (h : cocycle F) : (K (TopCat.of X)).opcycles 1 ⟶ AddCommGrpCat.of A :=
  (K (TopCat.of X)).descOpcycles (edgeValue F) 2 (by simp) (boundary_zero h)

def onH (h : cocycle F) : (integral 1).obj (TopCat.of X) ⟶ AddCommGrpCat.of A :=
  (K (TopCat.of X)).homologyι 1 ≫ onQuotient h

theorem projects (h : cocycle F) (p : C(I,X)) :
    Chain.val p ≫ onQuotient h = evalOne (F p) := by
  rw [Chain.val,onQuotient,Category.assoc,HomologicalComplex.p_descOpcycles]
  have e : interval (X:=X) (simplex (X:=TopCat.of X) p)=p := by
    apply ContinuousMap.ext;intro t
    rw [interval,simplex,Equiv.apply_symm_apply]
    change p (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.homeomorphI.symm t))=p t
    rw [Homeomorph.apply_symm_apply]
  unfold Singular.segment
  rw [onCell,e]

theorem evaluates (h : cocycle F) (p : C(I,X)) (e : p 0=p 1) :
    loopClass (X:=TopCat.of X) p e ≫ onH h = evalOne (F p) := by
  change loopClass (X:=TopCat.of X) p e ≫ ((K (TopCat.of X)).homologyι 1 ≫ _) = _
  rw [loop_rep_assoc]
  exact (Category.assoc _ _ _).symm.trans (projects h p)

#print axioms evaluates
end LabelledSquare.Character
