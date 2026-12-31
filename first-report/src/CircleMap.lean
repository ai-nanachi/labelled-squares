/- Pass a closed path and a based contraction through the quotient
   identifying the endpoints. This proves a zero statement for the
   integral singular homology functor used in SquareGrid. -/
import ThirteenPath

noncomputable section
open scoped unitInterval
open CategoryTheory AlgebraicTopology
namespace LabelledSquare.Seam

def glue (u v : I) := u=0 ∧ v=1
abbrev RingTime := Quot glue

def time : C(I,RingTime) := ⟨Quot.mk glue,isQuotientMap_quot_mk.continuous⟩

theorem time_eq : time 0=time 1 := Quot.sound (show glue 0 1 from ⟨rfl,rfl⟩)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def descend (f : C(I,X)) (h : f 0=f 1) : C(RingTime,X) :=
  let e : ∀ u v : I, glue u v → f u=f v := by
    rintro _ _ ⟨rfl,rfl⟩
    exact h
  ⟨Quot.lift f e,continuous_quot_lift e f.continuous⟩

def ofLoop {x : X} (p : Path x x) : C(RingTime,X) :=
  descend p.toContinuousMap (p.source.trans p.target.symm)

theorem ofLoop_apply {x : X} (p : Path x x) (r : I) :
    ofLoop p (time r) = p r := rfl

def asMap {x : X} (p : Path x x) : TopCat.of RingTime ⟶ TopCat.of X :=
  TopCat.ofHom (ofLoop p)

theorem natural {x : X} (p : Path x x) (f : TopCat.of X ⟶ TopCat.of Y) :
    asMap (p.map f.hom.continuous) = asMap p ≫ f := by
  apply TopCat.ext
  intro t
  induction t using Quot.inductionOn
  rfl

variable {x : X} {p q : Path x x}

def swapped (h : p.Homotopy q) : C(I,C(I,X)) :=
  ContinuousMap.curry ⟨fun z : I × I => h (z.2,z.1),h.continuous.comp continuous_swap⟩

theorem agrees (h : p.Homotopy q) : swapped h 0=swapped h 1 := by
  apply ContinuousMap.ext
  intro s
  change h (s,0)=h (s,1)
  exact (h.prop' s 0 (Or.inl rfl)).trans
    ((p.source.trans p.target.symm).trans (h.prop' s 1 (Or.inr rfl)).symm)

def descended (h : p.Homotopy q) : TopCat.Homotopy (asMap p) (asMap q) where
  toFun r := descend (swapped h) (agrees h) r.2 r.1
  continuous_toFun :=
    ((descend (swapped h) (agrees h)).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left t := by
    induction t using Quot.inductionOn with
    | _ r => exact h.map_zero_left r
  map_one_left t := by
    induction t using Quot.inductionOn with
    | _ r => exact h.map_one_left r

theorem constant_zero (x : X) (k : ℕ) (nk : k≠0) :
    (integral k).map (asMap (Path.refl x)) = 0 := by
  let u : TopCat.of RingTime ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const _ ())
  let v : TopCat.of Unit ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const _ x)
  have h : asMap (Path.refl x) = u ≫ v := by
    apply TopCat.ext
    intro t
    induction t using Quot.inductionOn
    rfl
  have z : Limits.IsZero ((integral k).obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat k (AddCommGrpCat.of ℤ) (TopCat.of Unit) nk
  rw [h,(integral k).map_comp,z.eq_of_tgt ((integral k).map u) 0,Limits.zero_comp]

theorem homology_zero (hp : p.Homotopic (Path.refl x)) (k : ℕ) (nk : k≠0) :
    (integral k).map (asMap p) = 0 := by
  obtain ⟨h⟩ := hp
  exact (same_map (descended h) k).trans (constant_zero x k nk)

end LabelledSquare.Seam

namespace LabelledSquare.Thirteen
open Seam

def circuit : TopCat.of RingTime ⟶ TopCat.of (DF 13) := asMap tilesLoop

theorem killed (k : ℕ) (nk : k≠0) :
    (integral k).map circuit ≫ (integral k).map (gridCentres 13) = 0 := by
  rw [← Functor.map_comp]
  have h : asMap projected = circuit ≫ gridCentres 13 := natural tilesLoop (gridCentres 13)
  rw [← h]
  exact homology_zero points_contract k nk

theorem killed_square :
    (integral 1).map (circuit ≫ inc 13) ≫ (integral 1).map (centres 13) = 0 := by
  rw [Functor.map_comp,Category.assoc,← Functor.map_comp]
  exact killed 1 one_ne_zero

#print axioms killed_square
end LabelledSquare.Thirteen
