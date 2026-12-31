import PrizeQuestions
import Thirteen

/-!
# Translation from corners to centres

Every point of the source in the proof records a lower corner. The question
uses a centre. Translating by (½,½) on every factor intertwines the maps.
This argument works for every number of labels, before using the calculations
specific to 12 and 13.
-/

noncomputable section
open CategoryTheory
namespace FourByFourQuestion

open LabelledSquare.Statement
open LabelledSquare (Point Board Tiles Space actual Apart)

private theorem separated (x y : ℝ) :
    1 ≤ |x - y| ↔ x - 1/2 + 1 ≤ y - 1/2 ∨ y - 1/2 + 1 ≤ x - 1/2 := by
  rw [le_abs]
  constructor
  · rintro (a | a)
    · right; linarith
    · left; linarith
  · rintro (a | a)
    · right; linarith
    · left; linarith

/-- Recover a lower corner from a complex centre. -/
def corner (z : ℂ) : Point := fun d =>
  if d = 0 then z.re - 1/2 else z.im - 1/2

/-- Translating both centres by a half does not change either separation. -/
theorem gaps (z w : ℂ) :
    1 ≤ max |z.re - w.re| |z.im - w.im| ↔
      Apart (fun x y => x + 1 ≤ y) (corner z) (corner w) := by
  rw [le_max_iff, separated, separated]
  constructor
  · rintro (h | h)
    · exact ⟨0, by simpa [corner] using h⟩
    · exact ⟨1, by simpa [corner] using h⟩
  · rintro ⟨d, h⟩
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · left; simpa [corner] using h
    · right; simpa [corner] using h

/-- All inequalities are weak. A contact between sides is legal. -/
def fromCentres (n : ℕ) (z : SF n) : Squares n :=
  ⟨fun i => corner (z.val i), by
    apply (actual _).mpr
    constructor
    · intro i d
      obtain ⟨a,b,c,e⟩ := z.property.1 i
      change 0 ≤ corner (z.val i) d ∧ corner (z.val i) d ≤ 3
      unfold corner
      split <;> constructor <;> linarith
    · exact fun i j h => (gaps _ _).mp (z.property.2 i j h)⟩

theorem recover_corner (n : ℕ) (p : Squares n) (i : Fin n) :
    corner ((takeCentres n p).val i) = p.val i := by
  rw [formula]
  funext d
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [corner]

def toCentres (n : ℕ) (p : Squares n) : SF n :=
  ⟨(takeCentres n p).val, by
    have h := (actual _).mp p.property
    constructor
    · intro i
      obtain ⟨a,b⟩ := h.1 i 0
      obtain ⟨c,d⟩ := h.1 i 1
      rw [formula]
      dsimp
      constructor
      · linarith
      exact ⟨by linarith, by linarith, by linarith⟩
    · intro i j ne
      apply (gaps _ _).mpr
      rw [recover_corner, recover_corner]
      exact h.2 i j ne⟩

/-- Homeomorphism of actual spaces, with no grid hypothesis. -/
def translate (n : ℕ) : Squares n ≃ₜ SF n where
  toFun := toCentres n
  invFun := fromCentres n
  left_inv p := Subtype.ext (funext (recover_corner n p))
  right_inv z := by
    apply Subtype.ext
    funext i
    change (takeCentres n (fromCentres n z)).val i = z.val i
    rw [formula]
    apply Complex.ext <;> simp [fromCentres, corner]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp (takeCentres n).hom.continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro d
    have z : Continuous (fun p : SF n => p.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    change Continuous (fun p : SF n => corner (p.val i) d)
    unfold corner
    by_cases h : d = 0
    · simp only [h, ite_true]
      exact (Complex.continuous_re.comp z).sub continuous_const
    · simp only [h, ite_false]
      exact (Complex.continuous_im.comp z).sub continuous_const

def axes (n : ℕ) : TopCat.of (Squares n) ≅ TopCat.of (SF n) :=
  TopCat.isoOfHomeo (translate n)

/-- The square of maps commutes on the nose, before taking homology. -/
theorem sameMap (n : ℕ) :
    (axes n).hom ≫ inclusion n = takeCentres n := rfl

/-- Short route to the failure of the centre map alone.
Only the sixteen-slide obstruction is needed here. -/
theorem integral_obstruction : ¬ Function.Injective (onH₁ ℤ 13) := by
  intro inj
  apply negative_thirteen.1
  rw [← sameMap, Functor.map_comp]
  exact inj.comp (ConcreteCategory.bijective_of_isIso
    ((LabelledSquare.integral 1).map (axes 13).hom)).1

#print axioms integral_obstruction
#print axioms translate
#print axioms sameMap
end FourByFourQuestion
