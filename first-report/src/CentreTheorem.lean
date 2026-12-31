/- End-to-end statements for the literal centre map. All homology
   in this file is singular homology with integer coefficients. -/
import WindingBasis

noncomputable section
open CategoryTheory
namespace LabelledSquare.Statement
open Projection Classification FourByFour FourByFour.Compression

def centres12 : SquareH 12 ≃+ PointH 12 :=
  AddEquiv.ofBijective (centreH 12) ⟨mono12,full12⟩

theorem positive_twelve :
    Function.Bijective ((integral 1).map (takeCentres 12)) ∧
    IsIso ((integral 1).map (takeCentres 12)) := by
  refine ⟨⟨mono12,full12⟩,?_⟩
  exact ⟨⟨AddCommGrpCat.ofHom centres12.symm.toAddMonoidHom,
    AddCommGrpCat.ext (fun x => centres12.symm_apply_apply x),
    AddCommGrpCat.ext (fun x => centres12.apply_symm_apply x)⟩⟩

def plane12 : PointH 12 ≃+ (Fin 66 → ℤ) :=
  (target12 (Cells.vertex Cells.dozen)).trans (reindex (enumerate discrete_result.1))
def plane13 : PointH 13 ≃+ (Fin 78 → ℤ) :=
  (target13 (Cells.vertex Cells.extra)).trans (reindex (enumerate discrete_result.2.1))

theorem normal12 (x : (integral 1).obj (TopCat.of (Squares 12))) :
    plane12 ((integral 1).map (takeCentres 12) x)=H12 x :=
  congrArg (reindex (enumerate discrete_result.1)) (recover12 (Cells.vertex Cells.dozen) x)
theorem normal13 (x : (integral 1).obj (TopCat.of (Squares 13))) :
    plane13 ((integral 1).map (takeCentres 13) x)=(H13 x).1 :=
  congrArg (reindex (enumerate discrete_result.2.1)) (recover13 (Cells.vertex Cells.extra) x)

/-- In these coordinates the centre map drops the single binary coordinate. -/
def split13 : SquareH 13 ≃+ (PointH 13 × ZMod 2) :=
  H13.trans (plane13.symm.prodCongr (AddEquiv.refl _))

theorem first13 (x : SquareH 13) :
    (split13 x).1=(integral 1).map (takeCentres 13) x := by
  change plane13.symm (H13 x).1=_
  rw [← normal13,AddEquiv.symm_apply_apply]

theorem id13 (y : PointH 13) (b : ZMod 2) :
    (integral 1).map (takeCentres 13) (split13.symm (y,b))=y := by
  rw [← first13,AddEquiv.apply_symm_apply]

/-- The nonzero element of the kernel is the specified sixteen-slide class. -/
theorem identifies :
    split13 (obstruction (1:ℤ))=(0,1) := by
  have h : (split13 (obstruction (1:ℤ))).1=0 := by
    rw [first13]
    exact congrArg (fun u : Singular.R ⟶ PointH 13 => u (1:ℤ)) vanishes
  have p : ∀ t : ZMod 2, t=0 ∨ t=1 := by decide +kernel
  refine Prod.ext h ((p _).resolve_left ?_)
  intro g
  exact nonzero (Crossing.on_one (split13.injective ((Prod.ext h g).trans (map_zero _).symm)))

theorem exact_thirteen :
    Function.Surjective ((integral 1).map (takeCentres 13)) ∧
    (obstruction (1:ℤ))≠0 ∧ obstruction (1:ℤ)+obstruction (1:ℤ)=0 ∧
    (∀ x, (integral 1).map (takeCentres 13) x=0 ↔ x=0 ∨ x=obstruction (1:ℤ)) := by
  have ne : obstruction (1:ℤ) ≠ 0 := fun e => nonzero (Crossing.on_one e)
  refine ⟨full13,ne,?_,?_⟩
  · exact congrArg (fun f : Singular.R ⟶ SquareH 13 => f (1:ℤ)) obstruction_double
  · obtain ⟨τ,_,_,all⟩ := kernel13
    have eq : obstruction (1:ℤ)=τ := ((all _).mp
      (congrArg (fun u : Singular.R ⟶ PointH 13 => u (1:ℤ)) vanishes)).resolve_left ne
    rw [eq]
    exact all

theorem centre_classification :
    IsIso ((integral 1).map (takeCentres 12)) ∧
    (∃ e : SquareH 13 ≃+ (PointH 13 × ZMod 2),
      (∀ x, (e x).1=(integral 1).map (takeCentres 13) x) ∧
      e (obstruction (1:ℤ))=(0,1)) ∧
    Nonempty (PointH 12 ≃+ (Fin 66 → ℤ)) ∧ Nonempty (PointH 13 ≃+ (Fin 78 → ℤ)) :=
  ⟨positive_twelve.2,⟨split13,first13,identifies⟩,⟨plane12⟩,⟨plane13⟩⟩

/-- Every homomorphism to point homology kills the same concrete element
    of order two. In particular, a different choice of coordinates cannot
    give an abstract integral isomorphism at thirteen labels. -/
theorem no_embedding_thirteen (f : SquareH 13 →+ PointH 13) :
    ¬Function.Injective f := by
  intro inj
  let a := obstruction (1:ℤ)
  have kill : f a=0 := by
    apply plane13.injective
    have d : a+a=0 := exact_thirteen.2.2.1
    have e := congrArg (fun z => plane13 (f z)) d
    simp only [map_add,map_zero] at e
    rw [map_zero]
    funext i
    have u := congrFun e i
    change plane13 (f a) i + plane13 (f a) i = 0 at u
    change plane13 (f a) i=0
    omega
  exact exact_thirteen.2.1 (inj (kill.trans (map_zero f).symm))

/-- The two abstract group questions with integral coefficients. -/
theorem ordered_answers :
    Nonempty (SquareH 12 ≃+ PointH 12) ∧ ¬Nonempty (SquareH 13 ≃+ PointH 13) := by
  refine ⟨⟨centres12⟩,?_⟩
  rintro ⟨e⟩
  exact no_embedding_thirteen e.toAddMonoidHom e.injective

#print axioms no_embedding_thirteen
#print axioms ordered_answers

#print axioms positive_twelve
#print axioms normal12
#print axioms normal13
#print axioms identifies
#print axioms exact_thirteen
#print axioms centre_classification
end LabelledSquare.Statement
