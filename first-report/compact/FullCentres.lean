import CentreMap
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Module.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions

/- Relabelling.lean -/
section FileRelabelling
/- Relabelling means precomposition by a bijection of the labels,
   both on the ordered point space and on the actual square space. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Rename
open FourByFour FourByFour.Compression
open Statement Projection Classification Reading Realize Singular
open LabelledSquare.Motion
variable {n : ℕ} {w : List Move} {i j : Fin n}

variable (ρ : Equiv.Perm (Fin n))

theorem perm_cont {X : Type} [TopologicalSpace X] {P : (Fin n → X) → Prop} :
    Continuous (fun p : Subtype P => p.val ∘ ρ) := by
  apply continuous_pi
  intro i
  exact continuous_pi_iff.mp (continuous_subtypeVal (p:=P)) (ρ i)

def grid : gr n ⟶ gr n := TopCat.ofHom
  ⟨fun p : DF n => ⟨p.val ∘ ρ,(fun i a => p.property.1 (ρ i) a),fun _ _ e =>
    p.property.2 _ _ (ρ.injective.ne e)⟩,(perm_cont ρ).subtype_mk _⟩

def squares : TopCat.of (Squares n) ⟶ TopCat.of (Squares n) := TopCat.ofHom
  ⟨fun p : Squares n => ⟨p.val ∘ ρ,(fun i => p.property.1 (ρ i)),fun _ _ e =>
    p.property.2 _ _ (ρ.injective.ne e)⟩,(perm_cont ρ).subtype_mk _⟩

def points : TopCat.of (Points n) ⟶ TopCat.of (Points n) := TopCat.ofHom
  ⟨fun p : Points n => ⟨p.val ∘ ρ,p.property.comp ρ.injective⟩,(perm_cont ρ).subtype_mk _⟩

theorem natural : squares ρ ≫ takeCentres n=takeCentres n ≫ points ρ := rfl
theorem subcomplex : grid ρ ≫ intoSquares n=intoSquares n ≫ squares ρ := rfl

def onX : SquareH n →+ SquareH n := ((integral 1).map (squares ρ)).hom
def onY : PointH n →+ PointH n := ((integral 1).map (points ρ)).hom

theorem interchange (x : SquareH n) :
    centreH n (onX ρ x)=onY ρ (centreH n x) := by
  have a := congrArg (integral 1).map (natural ρ)
  rw [Functor.map_comp,Functor.map_comp] at a
  exact congrArg (fun g : SquareH n ⟶ PointH n => g x) a

theorem slides (p : Sites n) (w : List Move) (t : I) :
    motion (p ∘ ρ) w t=motion p w t ∘ ρ := by
  induction w generalizing p t with
  | nil => rfl
  | cons m w ih =>
    change (Path.trans (straight (p ∘ ρ) (after (p ∘ ρ) m)) (motion (after (p ∘ ρ) m) w)) t =
      (Path.trans (straight p (after p m)) (motion (after p m) w)) t ∘ ρ
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    · exact ih (after p m) _

variable (o : Origin n)

def sites := seats o.home o.size ∘ ρ
def row := List.ofFn (sites ρ o)

theorem roster : o.home.Perm (row ρ o) := by
  have h := onBoard o.good o.size
  apply (List.perm_ext_iff_of_nodup o.good.different
    (List.nodup_ofFn.mpr (h.inj.comp ρ.injective))).mpr
  intro a
  constructor
  · intro e
    have k : a∈List.ofFn (seats o.home o.size) := by rw [seats_list];exact e
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp k
    exact List.mem_ofFn.mpr ⟨ρ.symm i,by change seats o.home o.size (ρ (ρ.symm i))=a;rw [Equiv.apply_symm_apply,hi]⟩
  · intro e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    exact h.mem (ρ i)

theorem row_good : FourByFour.Motion.Good (row ρ o) :=
  ⟨(roster ρ o).nodup_iff.mp o.good.different,fun a g =>
    o.good.on a ((roster ρ o).mem_iff.mpr g)⟩
theorem row_size : (row ρ o).length=n := List.length_ofFn

def rotated : Origin n := ⟨row ρ o,row_good ρ o,row_size ρ o⟩

theorem row_seats : seats (rotated ρ o).home (rotated ρ o).size = sites ρ o :=
  seats_eq rfl _

theorem closes (e : play o.home w=some o.home) :
    play (rotated ρ o).home w=some (rotated ρ o).home := by
  obtain ⟨r,_,f⟩ := runPerm (roster ρ o) e
  have eq : r=row ρ o := by
    rw [← Winding.play_traces f]
    exact (List.map_congr_left (g:=id) (fun _ h =>
      Winding.baseFixed e ((roster ρ o).mem_iff.mpr h))).trans (List.map_id _)
  exact f.trans (congrArg some eq)

theorem with_grid (e : play o.home w=some o.home) :
    classOf o e ≫ (integral 1).map (grid ρ) = classOf (rotated ρ o) (closes ρ o e) := by
  let c := gridLoop (onBoard o.good o.size) e
  let r := rotated ρ o
  let d := gridLoop (onBoard r.good r.size) (closes ρ o e)
  have z : (grid ρ).hom.comp c.toContinuousMap = d.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change motion (seats o.home o.size) w t ∘ ρ = motion (seats r.home r.size) w t
    rw [show seats r.home r.size=sites ρ o from row_seats ρ o]
    exact (slides ρ _ _ _).symm
  have g := push_loop (X:=gr n) c.toContinuousMap (c.source.trans c.target.symm) (grid ρ)
  refine g.trans ?_
  apply (cancel_mono ((K (gr n)).homologyι 1)).mp
  change loopClass _ _ ≫ _ = loopClass (X:=gr n) d.toContinuousMap (d.source.trans d.target.symm) ≫ _
  rw [loop_rep,loop_rep,z]

theorem with_squares (e : play o.home w=some o.home) :
    liftClass o e ≫ (integral 1).map (squares ρ)=liftClass (rotated ρ o) (closes ρ o e) := by
  rw [liftClass,liftClass,Category.assoc,← Functor.map_comp,← subcomplex,Functor.map_comp,
    ← Category.assoc,with_grid]

#print axioms interchange
#print axioms with_squares

end LabelledSquare.Rename
end
end FileRelabelling

/- InvariantBit.lean -/
section FileInvariantBit
/- A relabelled loop at the original set of sites has a different
   ordered starting board. Move it back to the chosen base board.
   In the rank presentation this operation is conjugation. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Rename
open FourByFour FourByFour.Compression
open Statement Projection Classification Reading Realize Singular
open LabelledSquare.Motion
variable {n : ℕ} {w : List Move} {i j : Fin n}

open FourByFour.Census
variable (o b : Origin n) (hn : Allowed n)

theorem circled (e : play b.home w=some b.home) :
    classOf b e=classOf o (o.circle_closed hn b.good b.size e) := by
  apply (cancel_mono ((K (gr n)).homologyι 1)).mp
  have u := in_chains (onBoard b.good b.size) (seats_list _ _) e
  have a := around o hn b.good b.size e
  rw [take,o.flux_path hn b.good b.size e,Origin.liftCell,raw_box,add_comm,
    add_sub_cancel_right] at a
  exact u.trans (a.symm.trans
    (in_chains (onBoard o.good o.size) (seats_list _ _) (o.circle_closed hn b.good b.size e)).symm)

theorem reroot (ρ : Equiv.Perm (Fin n)) (e : play o.home w=some o.home) :
    onX ρ (liftClass o e (1:ℤ)) =
      liftClass o (o.circle_closed hn (rotated ρ o).good (rotated ρ o).size (closes ρ o e)) (1:ℤ) := by
  have c := with_squares ρ o e
  unfold liftClass at c
  rw [circled o (rotated ρ o) hn (closes ρ o e)] at c
  exact congrArg (fun f : R ⟶ SquareH n => f (1:ℤ)) c

include hn in
theorem product_circle (h : o.home.Perm b.home) (e : play b.home w=some b.home) :
    FourByFour.Motion.product n o.home (o.circle b.home b.home w) =
      FourByFour.Strip.conjug (FourByFour.Motion.product n b.home (undo (o.approach b.home)))
        (FourByFour.Motion.product n o.home w) := by
  have u := o.toVertex hn b.good b.size
  have g : Route n o.home b.home (o.approach b.home) :=
    ⟨o.good,o.size,_,List.Perm.refl _,u⟩
  have v : FourByFour.Motion.product n b.home (undo (o.approach b.home))*FourByFour.Motion.product n o.home (o.approach b.home)=1 :=
    ((g.rev.mul _).symm.trans ((Deform.otherWay g).stable hn))
  unfold Origin.circle FourByFour.Strip.conjug
  rw [(FourByFour.Motion.append ((Spin.play_append u w).trans e) _ n).2,
    (FourByFour.Motion.append u w n).2,FourByFour.Strip.inv_unique v,productNames n h w]

theorem parity_circle (o b : Origin 13) (h : o.home.Perm b.home)
    (e : play b.home w=some b.home) (v : play o.home w=some o.home) :
    FourByFour.Motion.parity o.home (o.circle b.home b.home w) =
      FourByFour.Motion.parity o.home w := by
  unfold FourByFour.Motion.parity FourByFour.Motion.class13 FourByFour.Motion.grade
  rw [product_circle o b Cells.extra h e]
  exact FourByFour.Book.More.signInvariant _ _
    (FourByFour.Motion.pure_path Cells.extra o.good o.size v)

theorem coordination (o : Origin 13) (e : play o.home w=some o.home) :
    (thirteen o (liftClass o e (1:ℤ))).2=bit (FourByFour.Motion.parity o.home w) := by
  change (coordinates13 o (toValues o Cells.extra _)).2=_
  rw [code_of_loop]
  rfl

theorem no_shear (o : Origin 13) (ρ : Equiv.Perm (Fin 13)) (x : SquareH 13) :
    (thirteen o (onX ρ x)).2=(thirteen o x).2 := by
  obtain ⟨w,e,rfl⟩ := rep o Cells.extra x
  rw [reroot o Cells.extra ρ e,coordination,coordination,
    parity_circle o (rotated ρ o) (roster ρ o) (closes ρ o e) e]

#print axioms parity_circle
#print axioms no_shear

end LabelledSquare.Rename
end
end FileInvariantBit

/- LabelAction.lean -/
section FileLabelAction
/- All pair coordinates transform by the underlying permutation.
   The order-two projection for thirteen labels has no additive
   correction from the free coordinates. -/

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Rename
open FourByFour FourByFour.Compression
open Statement Projection Classification Reading Realize Singular
open LabelledSquare.Motion
variable {n : ℕ} {w : List Move} {i j : Fin n}


variable (o : Origin n) (hn : Allowed n)
open FourByFour.Census

include hn in
theorem twoWays (e : play o.home w=some o.home) (ne : i≠j) :
    turns (seats o.home o.size i) (seats o.home o.size j) w =
    turns (seats o.home o.size j) (seats o.home o.size i) w := by
  have b := onBoard o.good o.size
  have c := FourByFour.Motion.pure_path hn o.good o.size e
  have d := FourByFour.Motion.winding hn o.good o.size e (b.mem i) (b.mem j) (b.inj.ne ne)
  have f := FourByFour.Motion.winding hn o.good o.size e (b.mem j) (b.mem i) (b.inj.ne ne.symm)
  rw [FourByFour.Book.value _ c] at d f
  apply neg_injective
  rw [← d,← f]
  exact FourByFour.Book.twoOrders (book n) (decode n) (FourByFour.Motion.model hn) c _ _

include o hn in
theorem symmetry (x : SquareH n) (h : i≠j) :
    winding h (centreH n x)=winding h.symm (centreH n x) := by
  obtain ⟨w,e,rfl⟩ := rep o hn x
  rw [winding_loop,winding_loop]
  exact twoWays o hn e h

include o hn in
theorem natural_winding (x : SquareH n) (ρ : Equiv.Perm (Fin n)) (h : i≠j) :
    winding h (centreH n (onX ρ x))=winding (ρ.injective.ne h) (centreH n x) := by
  obtain ⟨w,e,rfl⟩ := rep o hn x
  have t : onX ρ (liftClass o e (1:ℤ))=liftClass (rotated ρ o) (closes ρ o e) (1:ℤ) :=
    congrArg (fun f : R ⟶ SquareH n => f (1:ℤ)) (with_squares ρ o e)
  rw [t,winding_loop,winding_loop,row_seats]
  rfl

theorem invariant_bit (x : SquareH 13) (ρ : Equiv.Perm (Fin 13)) :
    (split13 (onX ρ x)).2=(split13 x).2 :=
  no_shear (Cells.vertex Cells.extra) ρ x

theorem fixed_class (ρ : Equiv.Perm (Fin 13)) :
    onX ρ (obstruction (1:ℤ))=obstruction (1:ℤ) := by
  apply split13.injective
  refine Prod.ext ?_ (invariant_bit _ _)
  have h : centreH 13 (obstruction (1:ℤ))=0 :=
    congrArg (fun f : Singular.R ⟶ PointH 13 => f (1:ℤ)) vanishes
  rw [first13,first13]
  change centreH 13 (onX ρ (obstruction (1:ℤ)))=centreH 13 (obstruction (1:ℤ))
  rw [interchange,h,map_zero]

theorem point_action (hn : Allowed n) (ρ : Equiv.Perm (Fin n)) (y : PointH n) (e : i≠j) :
    winding e (onY ρ y)=winding (ρ.injective.ne e) y ∧ winding e y=winding e.symm y := by
  have s : Function.Surjective (centreH n) := by
    rcases hn with rfl|rfl
    · exact full12
    · exact full13
  obtain ⟨x,rfl⟩ := s y
  rw [← interchange]
  exact ⟨natural_winding (Cells.vertex hn) hn _ _ _,symmetry (Cells.vertex hn) hn _ _⟩

theorem equivariance :
    (∀ n : ℕ, Allowed n → ∀ ρ : Equiv.Perm (Fin n), ∀ x : SquareH n, ∀ i j : Fin n, ∀ e : i≠j,
      winding e (centreH n (onX ρ x)) = winding (ρ.injective.ne e) (centreH n x)) ∧
    (∀ ρ : Equiv.Perm (Fin 13), ∀ x : SquareH 13, (split13 (onX ρ x)).2=(split13 x).2) ∧
    (∀ ρ : Equiv.Perm (Fin 13), onX ρ (obstruction (1:ℤ))=obstruction (1:ℤ)) :=
  ⟨fun _ h ρ x _ _ e => natural_winding (Cells.vertex h) h x ρ e,
    fun ρ x => invariant_bit x ρ,fixed_class⟩

#print axioms symmetry
#print axioms natural_winding
#print axioms invariant_bit
#print axioms fixed_class
#print axioms point_action
#print axioms equivariance

end LabelledSquare.Rename
end
end FileLabelAction

/- Scalars.lean -/
section FileScalars
/- Change of coefficients through the actual simplicial chain functor.
   All coefficient groups are objects of AddCommGrpCat in universe 0. -/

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
end
end FileScalars

/- Access.lean -/
section FileAccess
/- Fix one starting point in each path component. The choices produce
   a right inverse on the image of the first differential for every
   coefficient object at once, functorial in that object. -/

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
end
end FileAccess

/- NormalCycle.lean -/
section FileNormalCycle
/- Subtract access paths at the boundary and read the resulting
   cycle. This gives a natural retraction for coefficient changes. -/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

def adjust (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).X 1 ⟶ (Ch X A).X 1 :=
  𝟙 _ - (Ch X A).d 1 0 ≫ access X A

theorem closed (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    adjust X A ≫ (Ch X A).d 1 0=0 := by
  rw [adjust,Preadditive.sub_comp,Category.id_comp,Category.assoc,cut,sub_self]

theorem on_cycles (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).iCycles 1 ≫ adjust X A=(Ch X A).iCycles 1 := by
  rw [adjust,Preadditive.comp_sub,Category.comp_id,← Category.assoc,
    iCycles_d,Limits.zero_comp,sub_zero]

theorem adjusted (X : TopCat.{0}) (a : A) :
    (put X a).f 1 ≫ adjust X A=adjust X R ≫ (put X a).f 1 := by
  rw [adjust,adjust,Preadditive.comp_sub,Preadditive.sub_comp,Category.comp_id,
    Category.id_comp,(put X a).comm_assoc,commute,Category.assoc]

def read (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : (Ch X A).X 1 ⟶ H₁ X A :=
  (Ch X A).liftCycles (adjust X A) 0 (by simp) (closed X A) ≫ (Ch X A).homologyπ 1

@[reassoc] theorem representative (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    read X A ≫ (Ch X A).homologyι 1=adjust X A ≫ (Ch X A).pOpcycles 1 := by
  rw [read,Category.assoc,homology_π_ι,liftCycles_i_assoc]

@[reassoc] theorem unchanged (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).iCycles 1 ≫ read X A=(Ch X A).homologyπ 1 := by
  apply (cancel_mono ((Ch X A).homologyι 1)).mp
  rw [Category.assoc,representative,← Category.assoc,on_cycles,homology_π_ι]

@[reassoc] theorem kills (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).d 2 1 ≫ read X A=0 := by
  apply (cancel_mono ((Ch X A).homologyι 1)).mp
  rw [Category.assoc,representative,← Category.assoc,adjust,Preadditive.comp_sub,
    Category.comp_id,← Category.assoc,d_comp_d,Limits.zero_comp,sub_zero,d_pOpcycles,Limits.zero_comp]

theorem read_natural (X : TopCat.{0}) (a : A) :
    (put X a).f 1 ≫ read X A=read X R ≫ unitMap X a := by
  apply (cancel_mono ((Ch X A).homologyι 1)).mp
  rw [Category.assoc,representative,← Category.assoc,adjusted,Category.assoc,
    Category.assoc (read X R),unitMap,homologyι_naturality,
    representative_assoc,p_opcyclesMap]

theorem read_epi {f g : H₁ X A ⟶ D} (h : read X A ≫ f=read X A ≫ g) : f=g := by
  apply (cancel_epi ((Ch X A).homologyπ 1)).mp
  rw [← unchanged,Category.assoc,Category.assoc,h]

/-- Scalars times integral classes jointly generate first homology.
    Neither path connectedness nor freeness of the coefficients is assumed. -/
theorem ext_H {f g : H₁ X A ⟶ D}
    (h : ∀ a : A, unitMap X a ≫ f=unitMap X a ≫ g) : f=g := by
  apply read_epi
  apply by_scalars
  intro a
  rw [← Category.assoc,← Category.assoc,read_natural,Category.assoc,Category.assoc,h]

#print axioms read_natural
#print axioms ext_H

end LabelledSquare.Coefficients
end
end FileNormalCycle

/- UniversalH1.lean -/
section FileUniversalH1
/- Every bilinear homological value on integral classes and
   coefficients extends uniquely to homology with those coefficients.
   This is the universal property of the tensor product in degree one. -/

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
end
end FileUniversalH1

/- ChangeOfRing.lean -/
section FileChangeOfRing
/- Naturality of integral homology tensored with an arbitrary
   abelian coefficient group, in singular degree one. -/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

open scoped TensorProduct

def tensor {M N : Type} [AddCommGroup M] [AddCommGroup N] :
    M →+ N →+ (M ⊗[ℤ] N) :=
  AddMonoidHom.mk'
    (fun m => AddMonoidHom.mk' (fun n => m ⊗ₜ[ℤ] n) (TensorProduct.tmul_add m))
    (fun m m' => AddMonoidHom.ext (fun n => TensorProduct.add_tmul m m' n))

def lift {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (f : M →+ N →+ P) : (M ⊗[ℤ] N) →+ P :=
  TensorProduct.liftAddHom f (by
    intro r m n
    rw [map_zsmul,map_zsmul]
    rfl)

def decode (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : (H₁ X R ⊗[ℤ] A) →+ H₁ X A :=
  lift (weigh X A)
def encode (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : H₁ X A →+ (H₁ X R ⊗[ℤ] A) :=
  (extend (X:=X) (A:=A) (D:=AddCommGrpCat.of (H₁ X R ⊗[ℤ] A)) tensor).hom

theorem encode_pure (x : H₁ X R) (a : A) :
    encode X A (weigh X A x a)=x ⊗ₜ[ℤ] a :=
  formula (X:=X) (A:=A) (D:=AddCommGrpCat.of (H₁ X R ⊗[ℤ] A)) tensor x a

theorem decode_pure (x : H₁ X R) (a : A) :
    decode X A (x ⊗ₜ[ℤ] a)=weigh X A x a := rfl

theorem left (z : H₁ X A) : decode X A (encode X A z)=z := by
  have h : (decode X A).comp (encode X A)=AddMonoidHom.id (H₁ X A) := by
    apply ext_value (D:=H₁ X A)
    intro x a
    rw [AddMonoidHom.comp_apply,encode_pure,decode_pure,AddMonoidHom.id_apply]
  exact DFunLike.congr_fun h z

theorem right (u : H₁ X R ⊗[ℤ] A) : encode X A (decode X A u)=u := by
  induction u using TensorProduct.inductionOn with
  | tmul x a => rw [decode_pure,encode_pure]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

def comparison (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : H₁ X A ≃+ (H₁ X R ⊗[ℤ] A) :=
  { (encode X A) with
    invFun := decode X A
    left_inv := left
    right_inv := right }

theorem comparison_naturality (g : X ⟶ Y) (z : H₁ X A) :
    comparison Y A (top g A z)=
      TensorProduct.map ((top g R).hom.toIntLinearMap) (LinearMap.id : A →ₗ[ℤ] A)
        (comparison X A z) := by
  let v := TensorProduct.map ((top g R).hom.toIntLinearMap) (LinearMap.id : A →ₗ[ℤ] A)
  have h : (encode Y A).comp (top g A).hom=v.toAddMonoidHom.comp (encode X A) := by
    apply ext_value (D:=AddCommGrpCat.of (H₁ Y R ⊗[ℤ] A))
    intro x a
    change encode Y A (top g A (weigh X A x a))=v (encode X A (weigh X A x a))
    rw [weigh_nat,encode_pure,encode_pure]
    unfold v
    rw [TensorProduct.map_tmul];rfl
  exact DFunLike.congr_fun h z

#print axioms comparison
#print axioms comparison_naturality

end LabelledSquare.Coefficients
end
end FileChangeOfRing

/- BinaryFactor.lean -/
section FileBinaryFactor
/- The coefficient group contributed by the binary summand. -/
/- Keep the same instance search path as for Dimensions in both layouts. -/

noncomputable section
open scoped TensorProduct
namespace LabelledSquare.Coefficients

def twice (G : Type) [AddCommGroup G] : G →+ G :=
  AddMonoidHom.id G + AddMonoidHom.id G

abbrev ModTwo (G : Type) [AddCommGroup G] := G ⧸ (twice G).range

variable (G : Type) [AddCommGroup G]

def cutTwo : G →+ ModTwo G := QuotientAddGroup.mk' _
theorem cut_zero (a : G) : cutTwo G a = 0 ↔ ∃ b : G, b+b=a := by
  exact (QuotientAddGroup.eq_zero_iff _).trans AddMonoidHom.mem_range

theorem cut_add : cutTwo G + cutTwo G=0 := by
  apply AddMonoidHom.ext
  intro a
  change cutTwo G a + cutTwo G a=0
  rw [← map_add]
  exact (cut_zero G _).mpr ⟨a,rfl⟩

theorem binary (k : ZMod 2) : k=0 ∨ k=1 := by
  exact (by decide +kernel : ∀ a : ZMod 2, a=0 ∨ a=1) k

theorem one_one : (1:ZMod 2)+1=0 := by decide +kernel

def digit : ZMod 2 →+ G →+ ModTwo G :=
  AddMonoidHom.mk' (fun k => if k=0 then 0 else cutTwo G) (by
    intro a b
    rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
      simp [one_one,cut_add])

def atOne : G →+ (ZMod 2 ⊗[ℤ] G) := tensor 1

theorem contains : (twice G).range ≤ (atOne G).ker := by
  rintro _ ⟨b,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  change (1:ZMod 2) ⊗ₜ[ℤ] (b+b) = 0
  rw [TensorProduct.tmul_add,← TensorProduct.add_tmul,one_one,TensorProduct.zero_tmul]

def uncut : ModTwo G →+ (ZMod 2 ⊗[ℤ] G) :=
  QuotientAddGroup.lift _ (atOne G) (contains G)

theorem on_bit (a : G) : lift (digit G) ((1:ZMod 2) ⊗ₜ[ℤ] a)=cutTwo G a := by
  change digit G 1 a=cutTwo G a
  simp [digit]

theorem uncut_cut (a : G) : uncut G (cutTwo G a)=(1:ZMod 2) ⊗ₜ[ℤ] a := rfl

def reduce : (ZMod 2 ⊗[ℤ] G) ≃+ ModTwo G where
  toFun := lift (digit G)
  invFun := uncut G
  left_inv u := by
    induction u using TensorProduct.inductionOn with
    | tmul k a =>
      rcases binary k with rfl|rfl
      · rw [TensorProduct.zero_tmul,map_zero,map_zero]
      · rw [on_bit,uncut_cut]
    | add u v h k => rw [map_add,map_add,h,k]
  right_inv u := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (twice G).range u
    exact on_bit G a
  map_add' := map_add _

theorem reduce_one (a : G) : reduce G ((1:ZMod 2) ⊗ₜ[ℤ] a)=cutTwo G a := on_bit G a

theorem divisible (h : ∀ a : G, ∃ b, b+b=a) : Subsingleton (ModTwo G) := by
  have z (u : ModTwo G) : u=0 := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (twice G).range u
    exact (cut_zero G a).mpr (h a)
  exact ⟨fun u v => (z u).trans (z v).symm⟩

def exponent_two (h : ∀ a : G, a+a=0) : ModTwo G ≃+ G :=
  (AddEquiv.ofBijective (cutTwo G) ⟨by
    intro a b e
    have k : cutTwo G (a-b)=0 := by rw [map_sub,e,sub_self]
    obtain ⟨v,hv⟩ := (cut_zero G _).mp k
    exact sub_eq_zero.mp (hv.symm.trans (h v)),
    QuotientAddGroup.mk'_surjective _⟩).symm

#print axioms reduce
#print axioms divisible
#print axioms exponent_two

end LabelledSquare.Coefficients
end
end FileBinaryFactor

/- ReadScalars.lean -/
section FileReadScalars
/- Transport a free frame, with or without one binary coordinate,
   from integral coefficients to any abelian group. -/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

open scoped TensorProduct

variable {T : Type} [AddCommGroup T] {m : ℕ}

def coord (A : AddCommGrpCat.{0}) (f : H₁ X R ≃+ T) :
    H₁ X A ≃+ (T ⊗[ℤ] A) :=
  (comparison X A).trans
    (TensorProduct.congr f.toIntLinearEquiv (LinearEquiv.refl ℤ A)).toAddEquiv

theorem coord_pure (f : H₁ X R ≃+ T) (x : H₁ X R) (a : A) :
    coord A f (weigh X A x a)=f x ⊗ₜ[ℤ] a := by
  change TensorProduct.congr f.toIntLinearEquiv (LinearEquiv.refl ℤ A)
    (encode X A (weigh X A x a))=_
  rw [encode_pure]
  rfl

def collect (m : ℕ) (A : AddCommGrpCat.{0}) :
    ((Fin m → ℤ) ⊗[ℤ] A) ≃+ (Fin m → A) :=
  ((TensorProduct.comm ℤ (Fin m → ℤ) A).trans
    (TensorProduct.piScalarRight ℤ ℤ A (Fin m))).toAddEquiv

def free (A : AddCommGrpCat.{0}) (f : H₁ X R ≃+ (Fin m → ℤ)) :
    H₁ X A ≃+ (Fin m → A) :=
  (coord A f).trans (collect m A)

theorem free_pure (f : H₁ X R ≃+ (Fin m → ℤ)) (x : H₁ X R) (a : A) :
    free A f (weigh X A x a)=fun i => f x i • a := by
  rw [free,AddEquiv.trans_apply,coord_pure]
  rfl

def mixed (A : AddCommGrpCat.{0}) (f : H₁ X R ≃+ ((Fin m → ℤ) × ZMod 2)) :
    H₁ X A ≃+ ((Fin m → A) × ModTwo A) :=
  ((coord A f).trans (TensorProduct.prodLeft ℤ ℤ (Fin m → ℤ) (ZMod 2) A).toAddEquiv).trans
    ((collect m A).prodCongr (reduce A))

theorem mixed_pure (f : H₁ X R ≃+ ((Fin m → ℤ) × ZMod 2))
    (x : H₁ X R) (a : A) :
    mixed A f (weigh X A x a)=
      (fun i => (f x).1 i • a,reduce A ((f x).2 ⊗ₜ[ℤ] a)) := by
  rw [mixed,AddEquiv.trans_apply,AddEquiv.trans_apply,coord_pure]
  rfl

theorem natural_free (g : X ⟶ Y) (A : AddCommGrpCat.{0})
    (f : H₁ X R ≃+ (Fin m → ℤ)) (p : H₁ Y R ≃+ (Fin m → ℤ))
    (e : ∀ x, p (top g R x)=f x) (z : H₁ X A) :
    free A p (top g A z)=free A f z := by
  have q : (free A p).toAddMonoidHom.comp (top g A).hom=(free A f).toAddMonoidHom := by
    apply ext_value (D:=AddCommGrpCat.of (Fin m → A))
    intro x a
    change free A p (top g A (weigh X A x a))=free A f (weigh X A x a)
    rw [weigh_nat,free_pure,free_pure,e]
  exact DFunLike.congr_fun q z

theorem natural_mixed (g : X ⟶ Y) (A : AddCommGrpCat.{0})
    (f : H₁ X R ≃+ ((Fin m → ℤ) × ZMod 2)) (p : H₁ Y R ≃+ (Fin m → ℤ))
    (e : ∀ x, p (top g R x)=(f x).1) (z : H₁ X A) :
    free A p (top g A z)=(mixed A f z).1 := by
  let u := (AddMonoidHom.fst (Fin m → A) (ModTwo A)).comp (mixed A f).toAddMonoidHom
  have q : (free A p).toAddMonoidHom.comp (top g A).hom=u := by
    apply ext_value (D:=AddCommGrpCat.of (Fin m → A))
    intro x a
    change free A p (top g A (weigh X A x a))=(mixed A f (weigh X A x a)).1
    rw [weigh_nat,free_pure,mixed_pure,e]
  exact DFunLike.congr_fun q z

#print axioms natural_free
#print axioms natural_mixed

end LabelledSquare.Coefficients
end
end FileReadScalars

/- EveryCoefficient.lean -/
section FileEveryCoefficient
/- Both centre maps for arbitrary abelian coefficients. -/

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
end
end FileEveryCoefficient

/- Fields.lean -/
section FileFields
/- Rational and two-element coefficients. The extra coordinate
   is placed at index 0 in the 79-entry array. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.AnyGroup
open Coefficients Statement

theorem isIso_of_bij {A B : AddCommGrpCat.{0}} (f : A ⟶ B) (h : Function.Bijective f) :
    IsIso f := by
  let e := AddEquiv.ofBijective f.hom h
  exact ⟨⟨AddCommGrpCat.ofHom e.symm.toAddMonoidHom,
    AddCommGrpCat.ext (fun x => e.symm_apply_apply x),
    AddCommGrpCat.ext (fun x => e.apply_symm_apply x)⟩⟩

theorem twelve_iso (G : Type) [AddCommGroup G] :
    IsIso ((homology G).map (takeCentres 12)) :=
  isIso_of_bij _ (bijective12 G)

theorem thirteen_iso (G : Type) [AddCommGroup G] :
    IsIso ((homology G).map (takeCentres 13)) ↔ ∀ a : G, ∃ b : G, b+b=a := by
  rw [← injective13_iff]
  constructor
  · intro _;exact AddCommGrpCat.injective_of_mono _
  · exact fun h => isIso_of_bij _ ⟨h,surjective13 _⟩

theorem half_field (K : Type) [Field K] (h : (2:K) ≠ 0) :
    IsIso ((homology K).map (takeCentres 13)) := by
  apply (thirteen_iso K).mpr
  intro a
  exact ⟨a / 2,by rw [← two_mul,mul_div_cancel₀ _ h]⟩

theorem rationals :
    IsIso ((homology ℚ).map (takeCentres 12)) ∧
    IsIso ((homology ℚ).map (takeCentres 13)) :=
  ⟨twelve_iso _,half_field _ (by norm_num)⟩

def extra {m : ℕ} (G : Type) [AddCommGroup G] :
    ((Fin m → G) × G) ≃+ (Fin (m+1) → G) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (m+1) => G))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem two_zero : ∀ a : ZMod 2, a+a=0 := by decide +kernel

def flat13 (G : Type) [AddCommGroup G] (h : ∀ a : G, a+a=0) :
    X 13 G ≃+ (Fin 79 → G) :=
  ((source13 G).trans ((AddEquiv.refl _).prodCongr (exponent_two G h))).trans (extra G)

theorem drop (G : Type) [AddCommGroup G] (h : ∀ a : G, a+a=0)
    (x : X 13 G) (i : Fin 78) :
    target13 G ((homology G).map (takeCentres 13) x) i=flat13 G h x i.succ := by
  rw [commute13]
  rfl

theorem head (G : Type) [AddCommGroup G] (h : ∀ a : G, a+a=0) (a : G) :
    flat13 G h (marked G a) 0=a := by
  unfold flat13
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,mark_coordinates]
  exact (exponent_two G h).apply_symm_apply a

theorem characteristic_two :
    IsIso ((homology (ZMod 2)).map (takeCentres 12)) ∧
    ¬ Function.Injective ((homology (ZMod 2)).map (takeCentres 13)) ∧
    (∃ e : X 13 (ZMod 2) ≃+ (Fin 79 → ZMod 2),
      (∀ x i, target13 (ZMod 2) ((homology (ZMod 2)).map (takeCentres 13) x) i=e x i.succ) ∧
      e (marked (ZMod 2) 1) 0=1) := by
  refine ⟨twelve_iso _,?_,flat13 (ZMod 2) two_zero,drop _ _,head _ _ _⟩
  rw [injective13_iff]
  intro h
  obtain ⟨b,hb⟩ := h 1
  exact one_ne_zero (hb.symm.trans (two_zero b))

#print axioms thirteen_iso
#print axioms half_field
#print axioms rationals
#print axioms characteristic_two
end LabelledSquare.AnyGroup
end
end FileFields

/- AllCentres.lean -/
section FileAllCentres
/- The splitting is equivariant over every abelian coefficient group.
   In particular no relabelling adds a function of the free coordinates
   to the last coordinate. -/

noncomputable section
open CategoryTheory
namespace LabelledSquare.AnyGroup
open Statement Classification Coefficients Rename
variable (G : Type) [AddCommGroup G]

def rem : X 13 G →+ ModTwo G :=
  (AddMonoidHom.snd (Fin 78 → G) (ModTwo G)).comp (source13 G).toAddMonoidHom

theorem rem_scalar (x : SquareH 13) (a : G) :
    rem G (weigh (TopCat.of (Squares 13)) (AddCommGrpCat.of G) x a) =
      reduce G (TensorProduct.tmul ℤ (H13 x).2 a) :=
  congrArg Prod.snd
    (mixed_pure (X:=TopCat.of (Squares 13)) (A:=AddCommGrpCat.of G) H13 x a)

theorem invariant (ρ : Equiv.Perm (Fin 13)) (x : X 13 G) :
    rem G ((homology G).map (squares ρ) x)=rem G x := by
  have h : (rem G).comp ((homology G).map (squares ρ)).hom=rem G := by
    apply ext_value (X:=TopCat.of (Squares 13)) (A:=AddCommGrpCat.of G)
      (D:=AddCommGrpCat.of (ModTwo G))
    intro z a
    change rem G (top (squares ρ) (AddCommGrpCat.of G)
      (weigh (TopCat.of (Squares 13)) (AddCommGrpCat.of G) z a))=_
    rw [weigh_nat]
    have e : (H13 (top (squares ρ) Singular.R z)).2=(H13 z).2 := invariant_bit z ρ
    erw [rem_scalar,rem_scalar,e]
  exact DFunLike.congr_fun h x

theorem equivariant (ρ : Equiv.Perm (Fin 13)) (x : X 13 G) :
    decompose13 G ((homology G).map (squares ρ) x) =
    ((homology G).map (points ρ) (decompose13 G x).1,(decompose13 G x).2) := by
  refine Prod.ext ?_ (invariant G ρ x)
  simp only [projection]
  have h := congrArg (homology G).map (Rename.natural ρ)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact congrArg (fun f : X 13 G ⟶ Y 13 G => f x) h

theorem lifted_fixed (ρ : Equiv.Perm (Fin 13)) (a : G) :
    (homology G).map (squares ρ) (marked G a)=marked G a := by
  apply (decompose13 G).injective
  rw [equivariant,mark_value]
  exact Prod.ext (map_zero ((homology G).map (points ρ)).hom) rfl

theorem kernel (x : X 13 G) :
    (homology G).map (takeCentres 13) x=0 ↔ ∃ a : G, x=marked G a := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (twice G).range (decompose13 G x).2
    refine ⟨a,(decompose13 G).injective ?_⟩
    rw [mark_value]
    exact Prod.ext ((projection G x).trans h) ha.symm
  · rintro ⟨a,rfl⟩
    rw [← projection,mark_value]

/-- Summary using the actual singular homology functor and centre map. -/
theorem full_result :
    IsIso ((homology G).map (takeCentres 12)) ∧
    Function.Surjective ((homology G).map (takeCentres 13)) ∧
    (IsIso ((homology G).map (takeCentres 13)) ↔ ∀ a : G, ∃ b : G, b+b=a) ∧
    ∃ e : X 13 G ≃+ (Y 13 G × ModTwo G),
      (∀ x, (e x).1=(homology G).map (takeCentres 13) x) ∧
      (∀ a : G, e (marked G a)=(0,cutTwo G a)) ∧
      (∀ ρ : Equiv.Perm (Fin 13), ∀ x, e ((homology G).map (squares ρ) x)=
        ((homology G).map (points ρ) (e x).1,(e x).2)) :=
  ⟨twelve_iso G,surjective13 G,thirteen_iso G,decompose13 G,projection G,mark_value G,equivariant G⟩

#print axioms equivariant
#print axioms lifted_fixed
#print axioms kernel
#print axioms full_result
end LabelledSquare.AnyGroup
end
end FileAllCentres

/- ScalarAction.lean -/
section FileScalarAction
/- The field action is induced by changing each simplex coefficient
   by multiplication. It does not rely on the coordinate count. -/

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
end
end FileScalarAction

/- Dimensions.lean -/
section FileDimensions
/- Actual vector space dimensions and the linear centre map. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LabelledSquare.FieldCase
open Coefficients Statement Classification AnyGroup
variable (k : Type) [Field k] {T : TopCat.{0}} {m : ℕ}

def basis (f : H₁ T Singular.R ≃+ (Fin m → ℤ)) :
    V k T ≃ₗ[k] (Fin m → k) :=
  (free (AddCommGrpCat.of k) f).toLinearEquiv (by
    refine lift_linear (free (AddCommGrpCat.of k) f).toAddMonoidHom ?_
    intro x c a
    change free (AddCommGrpCat.of k) f (single T k x (c*a)) =
      c • free (AddCommGrpCat.of k) f (single T k x a)
    rw [single,free_pure,free_pure]
    funext i
    exact smul_comm (f x i) c a)

def linear12 : V k (TopCat.of (Squares 12)) ≃ₗ[k] V k (TopCat.of (Points 12)) :=
  LinearEquiv.ofBijective (induced k (takeCentres 12)) (bijective12 k)

def odd13 (h : (2:k)≠0) :
    V k (TopCat.of (Squares 13)) ≃ₗ[k] V k (TopCat.of (Points 13)) :=
  LinearEquiv.ofBijective (induced k (takeCentres 13))
    ⟨(injective13_iff k).mpr (fun a => ⟨a/2,by rw [← two_mul,mul_div_cancel₀ _ h]⟩),
      surjective13 k⟩

theorem char2 (h : (2:k)=0) (x : k) : x+x=0 := by rw [← two_mul,h,zero_mul]

abbrev S (n : ℕ) := TopCat.of (Squares n)
abbrev P (n : ℕ) := TopCat.of (Points n)

def charBasis (h : (2:k)=0) : V k (S 13) ≃+ (Fin 79 → k) :=
  flat13 k (char2 k h)

theorem pure13 (h : (2:k)=0) (z : H₁ (S 13) Singular.R) (a : k) :
    charBasis k h (single (S 13) k z a) =
    extra k ((fun i => (H13 z).1 i • a),if (H13 z).2=0 then 0 else a) := by
  have e : source13 k (single (S 13) k z a)=
      (fun i => (H13 z).1 i • a,reduce k ((H13 z).2 ⊗ₜ[ℤ] a)) :=
    mixed_pure (X:=S 13) (A:=AddCommGrpCat.of k) H13 z a
  erw [charBasis,flat13,AddEquiv.trans_apply,AddEquiv.trans_apply,e]
  apply congrArg (extra k)
  refine Prod.ext rfl ?_
  change exponent_two k (char2 k h) (reduce k ((H13 z).2 ⊗ₜ[ℤ] a)) = if (H13 z).2=0 then 0 else a
  rcases binary (H13 z).2 with d|d
  · rw [d,TensorProduct.zero_tmul,map_zero,map_zero,ite_eq_left rfl]
  · rw [d,reduce_one,ite_eq_right one_ne_zero]
    exact (exponent_two k (char2 k h)).apply_symm_apply a

def even13 (h : (2:k)=0) : V k (S 13) ≃ₗ[k] (Fin 79 → k) :=
  (charBasis k h).toLinearEquiv (by
    refine lift_linear (T:=S 13) (charBasis k h).toAddMonoidHom ?_
    intro z c a
    change charBasis k h (single (S 13) k z (c*a)) =
      c • charBasis k h (single (S 13) k z a)
    rw [pure13 k h,pure13 k h]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (if (H13 z).2=0 then 0 else c*a)=c*(if (H13 z).2=0 then 0 else a)
      split <;> simp
    · exact smul_comm ((H13 z).1 j) c a)

theorem loses_one (h : (2:k)=0) (z : V k (S 13)) (i : Fin 78) :
    basis k (T:=P 13) plane13 (induced k (takeCentres 13) z) i=even13 k h z i.succ :=
  drop k (char2 k h) z i

theorem dimension {T : TopCat.{0}} (e : V k T ≃ₗ[k] (Fin m → k)) :
    Module.finrank k (V k T)=m := by rw [e.finrank_eq,Module.finrank_pi,Fintype.card_fin]

open scoped Classical in
theorem dimensions :
    Module.finrank k (V k (S 12))=66 ∧ Module.finrank k (V k (P 12))=66 ∧
    Module.finrank k (V k (S 13))=(if (2:k)=0 then 79 else 78) ∧
    Module.finrank k (V k (P 13))=78 := by
  let a := basis k (T:=P 13) plane13
  refine ⟨dimension k (basis k (T:=S 12) H12),dimension k (basis k (T:=P 12) plane12),?_,
    dimension k a⟩
  split
  · rename_i h;exact dimension k (even13 k h)
  · rename_i h;exact dimension k ((odd13 k h).trans a)

theorem two_field :
    Module.finrank (ZMod 2) (V (ZMod 2) (S 12))=66 ∧
    Module.finrank (ZMod 2) (V (ZMod 2) (S 13))=79 := by
  have d := dimensions (ZMod 2)
  exact ⟨d.1,d.2.2.1.trans (ite_eq_left (show (2:ZMod 2)=0 by decide +kernel))⟩

#print axioms pure13
#print axioms loses_one
#print axioms dimensions
#print axioms two_field
end LabelledSquare.FieldCase
end
end FileDimensions
