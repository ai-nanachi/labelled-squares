/- Public statement using the literal disjoint open squares and ordered
   complex centres. The coefficient group of the singular functor is ℤ. -/
import Detected

noncomputable section
open CategoryTheory
namespace LabelledSquare.Statement

/-- Configurations are indexed by labels. The lower corner is recorded
    for each open unit square in the fixed closed box [0,4]². -/
abbrev Squares (n : ℕ) := {p : Board n // Tiles p}
abbrev Points (n : ℕ) := {v : Fin n → ℂ // Function.Injective v}

def encode (p : Point) : ℂ := ⟨p 0,p 1⟩

theorem enc_injective : Function.Injective encode := by
  intro p q h
  funext d
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem encode_continuous : Continuous encode := by
  have e : encode = fun p : Point => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    funext p
    exact Complex.mk_eq_add_mul_I ..
  rw [e]
  fun_prop

def toPoints (n : ℕ) : TopCat.of (Plane n) ⟶ TopCat.of (Points n) :=
  TopCat.ofHom
    ⟨fun p => ⟨encode ∘ p.val,enc_injective.comp p.property⟩,by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact encode_continuous.comp
        (continuous_pi_iff.mp (continuous_subtypeVal (p:=fun v : Board n => Function.Injective v)) i)⟩

def toSpace (n : ℕ) : TopCat.of (Squares n) ⟶ TopCat.of (SF n) :=
  TopCat.ofHom ⟨fun p => ⟨p.val,(actual _).mp p.property⟩, continuous_subtypeVal.subtype_mk _⟩
def toSquares (n : ℕ) : TopCat.of (SF n) ⟶ TopCat.of (Squares n) :=
  TopCat.ofHom ⟨fun p => ⟨p.val,(actual _).mpr p.property⟩, continuous_subtypeVal.subtype_mk _⟩

@[simp] theorem roundtrip (n : ℕ) : toSquares n ≫ toSpace n = 𝟙 _ := rfl

def takeCentres (n : ℕ) : TopCat.of (Squares n) ⟶ TopCat.of (Points n) :=
  toSpace n ≫ centres n ≫ toPoints n

theorem formula (n : ℕ) (p : Squares n) (i : Fin n) :
    (takeCentres n p).val i = Complex.mk (p.val i 0 + 1/2) (p.val i 1 + 1/2) :=
  rfl

/-- The generator sent once around the explicit sixteen-slide loop. -/
def obstruction : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) :=
  Thirteen.inSquares ≫ (integral 1).map (toSquares 13)

theorem nonzero : obstruction ≠ 0 := by
  intro e
  apply Thirteen.singular_nonzero
  have g := congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
    u ≫ (integral 1).map (toSpace 13)) e
  change obstruction ≫ _ = 0 ≫ _ at g
  rw [obstruction,Category.assoc,← Functor.map_comp,roundtrip,(integral 1).map_id,
    Category.comp_id,Limits.zero_comp] at g
  exact g

theorem vanishes : obstruction ≫ (integral 1).map (takeCentres 13) = 0 := by
  rw [obstruction,Category.assoc,← Functor.map_comp,takeCentres,
    ← Category.assoc,roundtrip,Category.id_comp,Functor.map_comp,← Category.assoc,
    Thirteen.project_cycle,Limits.zero_comp]

theorem genuine_kernel :
    ∃ c : (integral 1).obj (TopCat.of (Squares 13)), c≠0 ∧
      (integral 1).map (takeCentres 13) c=0 := by
  refine ⟨obstruction (1:ℤ),?_,?_⟩
  · intro e
    apply nonzero
    apply AddCommGrpCat.ext
    intro z
    change ℤ at z
    change obstruction.hom (z:ℤ)=0
    change obstruction.hom (1:ℤ)=0 at e
    calc
      _ = obstruction.hom ((z:ℤ) • (1:ℤ)) := by simp
      _ = 0 := by rw [map_zsmul,e,smul_zero]
  · exact congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Points 13)) =>
      u (1:ℤ)) vanishes

theorem negative_thirteen :
    ¬ Function.Injective ((integral 1).map (takeCentres 13)) ∧
    ¬ IsIso ((integral 1).map (takeCentres 13)) := by
  obtain ⟨c,ne,e⟩ := genuine_kernel
  constructor
  · intro h
    exact ne (h (e.trans (map_zero ((integral 1).map (takeCentres 13)).hom).symm))
  · intro h
    apply nonzero
    apply (cancel_mono ((integral 1).map (takeCentres 13))).mp
    rw [vanishes,Limits.zero_comp]

#print axioms genuine_kernel
#print axioms negative_thirteen
end LabelledSquare.Statement
