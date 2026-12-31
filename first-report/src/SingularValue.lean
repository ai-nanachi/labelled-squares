/- A homological pairing for the local rule. The target can be any
   abelian group. Establishing the singular boundary identity only
   requires the three edges of a genuine continuous 2-simplex. -/
import SimplexTest

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval Simplicial
namespace LabelledSquare.Singular
open LabelledSquare.Dyadic
variable {X A : Type} [PseudoMetricSpace X] [AddCommGroup A] {f : X → X → A}

def evalOne (a : A) : R ⟶ AddCommGrpCat.of A := AddCommGrpCat.ofHom (zmultiplesHom A a)

theorem eval_one (a : A) : evalOne a (1:ℤ) = a := by
  change (zmultiplesHom A a) 1 = a
  rw [zmultiplesHom_apply,one_zsmul]

theorem eval_add (x y : A) : evalOne (x+y) = evalOne x + evalOne y := by
  apply AddCommGrpCat.ext
  intro k
  change (k:ℤ) • (x+y) = (k:ℤ) • x + (k:ℤ) • y
  rw [smul_add]

def cochain (f : X → X → A) : (K (TopCat.of X)).X 1 ⟶ AddCommGrpCat.of A :=
  Limits.Sigma.desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun c => evalOne (total f (curve c)))

theorem on_cell (f : X → X → A) (c : sx X _⦋1⦌) :
    (sx X).ιChainComplex c ≫ cochain f = evalOne (total f (curve c)) :=
  Limits.Sigma.ι_comp_desc (f:=fun _ : sx X _⦋1⦌ => R)
    (fun u => evalOne (total f (curve u))) c

theorem cocycle (h : Local f) : (K (TopCat.of X)).d 2 1 ≫ cochain f = 0 := by
  apply SSet.chainComplex_hom_ext
  intro c
  rw [← Category.assoc,SSet.ιChainComplex_d (n:=1),Fin.sum_univ_three]
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,on_cell,Limits.comp_zero]
  norm_num
  rw [← triangle_total h c,eval_add]
  abel

def pairing (h : Local f) :
    (integral 1).obj (TopCat.of X) ⟶ AddCommGrpCat.of A :=
  let L := K (TopCat.of X)
  L.homologyι 1 ≫ L.descOpcycles (cochain f) 2 (by simp) (cocycle h)

theorem evaluates (h : Local f) (p : C(I,X)) (e : p 0=p 1) :
    loopClass (X:=TopCat.of X) p e ≫ pairing h = evalOne (total f p) := by
  change loopClass (X:=TopCat.of X) p e ≫ ((K (TopCat.of X)).homologyι 1 ≫ _) = _
  rw [loop_rep_assoc,HomologicalComplex.p_descOpcycles]
  unfold segment
  exact (on_cell f (simplex (X:=TopCat.of X) p)).trans
    (congrArg (fun v => evalOne (total f v)) (curve_segment p))

theorem nontrivial (h : Local f) (p : C(I,X)) (e : p 0=p 1) (v : total f p ≠ 0) :
    loopClass (X:=TopCat.of X) p e ≠ 0 := by
  intro z
  apply v
  have g := evaluates h p e
  erw [z,Limits.zero_comp] at g
  exact (eval_one _).symm.trans (congrArg (fun u : R ⟶ AddCommGrpCat.of A => u (1:ℤ)) g.symm)

#print axioms nontrivial
end LabelledSquare.Singular
