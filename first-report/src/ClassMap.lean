/- Integration of a combinatorial class into singular homology.
   A return path for each vertex is used below only as a potential.
   Both the result and its inverse are defined on the actual quotients. -/
import PathSum

noncomputable section
open CategoryTheory
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Reading Singular
variable {n : ℕ} (o : Origin n) (hn : Allowed n) {u v : List Move}

abbrev gr (n : ℕ) := TopCat.of (DF n)

def intoQ : o.H → Chain.Target (DF n) :=
  Quotient.lift (s:=o.abelianEdits) (fun p => count n o.home p.val)
    (fun _ _ e => respects (abSame e))

def raw (a : Values o) := intoQ o a.elem

theorem raw_box (e : play o.home u=some o.home) :
    raw o ⟨o.box e⟩ = count n o.home u := rfl

theorem raw_add (x y : Values o) : raw o (x+y) = raw o x + raw o y := by
  obtain ⟨x⟩ := x;obtain ⟨y⟩ := y
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  exact count_add n u.property v.val

theorem raw_zero : raw o 0=0 := rfl

def asH1 : o.H → (R ⟶ HomGrid n) :=
  Quotient.lift (s:=o.abelianEdits) (fun p => classOf o p.property) (by
    intro p q e
    apply (cancel_mono ((K (gr n)).homologyι 1)).mp
    exact (in_chains (onBoard o.good o.size) (seats_list _ _) p.property).trans
      ((respects (abSame e)).trans (in_chains (onBoard o.good o.size) (seats_list _ _) q.property).symm))

def concrete (a : Values o) : R ⟶ HomGrid n := asH1 o a.elem

theorem realized (a : Values o) :
    concrete o a ≫ (K (gr n)).homologyι 1 = raw o a := by
  obtain ⟨a⟩ := a
  refine Quotient.inductionOn a ?_
  intro p
  exact in_chains (onBoard o.good o.size) (seats_list _ _) p.property

theorem from_add (a b : Values o) : concrete o (a+b) = concrete o a + concrete o b := by
  apply (cancel_mono ((K (gr n)).homologyι 1)).mp
  erw [Preadditive.add_comp,realized,realized,realized,raw_add]

def toGrid : AddCommGrpCat.of (Values o) ⟶ HomGrid n :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a : Values o => concrete o a (1:ℤ)) (by
    intro a b
    rw [from_add];rfl))

theorem from_compat (a : Values o) : evalOne a ≫ toGrid o = concrete o a := by
  apply AddCommGrpCat.ext
  intro z
  change ℤ at z
  change toGrid o ((zmultiplesHom (Values o) a) z) = (concrete o a) z
  rw [zmultiplesHom_apply]
  change (toGrid o).hom (z • a) = (concrete o a).hom z
  rw [map_zsmul]
  change z • ((concrete o a).hom 1) = _
  rw [← map_zsmul];simp

theorem toGrid_raw (a : Values o) :
    evalOne a ≫ (toGrid o ≫ (K (gr n)).homologyι 1) = raw o a := by
  erw [← Category.assoc,from_compat,realized]

theorem left_inverse :
    toGrid o ≫ readGrid o hn = 𝟙 _ := by
  apply AddCommGrpCat.ext; intro a
  change Values o at a
  obtain ⟨a⟩ := a
  refine Quotient.inductionOn a ?_
  intro p
  have eq := Reading.evaluates o hn p.property
  have e := congrArg (fun u : R ⟶ AddCommGrpCat.of (Values o) => u (1:ℤ)) eq
  exact e.trans (eval_one _)

theorem realizes_value (e : play o.home u=some o.home) :
    evalOne (⟨o.box e⟩ : Values o) ≫ toGrid o = classOf o e :=
  from_compat o _

#print axioms left_inverse
end LabelledSquare.Realize
