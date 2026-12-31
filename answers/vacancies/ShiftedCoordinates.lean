import VacancyRange
import Mathlib.Tactic.Linarith

/-!
# Reconcile the two coordinate conventions

The first report uses centres in [1/2,w-1/2] × [1/2,h-1/2].
Alpert, Kahle and MacPherson use [1,w] × [1,h] in their definition
of C(n;p,q) on pp. 2–3. Both inclusions have the ordered plane as
target. We translate that target as well as the source.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
namespace VacancyReading

def PaperFits (w h : ℝ) {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (∀ i, 1 ≤ (z i).re ∧ (z i).re ≤ w ∧ 1 ≤ (z i).im ∧ (z i).im ≤ h) ∧
  ∀ i j, i ≠ j → 1 ≤ |(z i).re-(z j).re| ∨ 1 ≤ |(z i).im-(z j).im|

abbrev PaperBoard (w h : ℝ) (n : ℕ) := {z : Fin n → ℂ // PaperFits w h z}

def paperInclusion (w h : ℝ) (n : ℕ) :
    TopCat.of (PaperBoard w h n) ⟶ TopCat.of (Points n) :=
  TopCat.ofHom ⟨fun z => ⟨z.val, by
    intro i j eq
    by_contra ne
    have apart := z.property.2 i j ne
    simp [eq] at apart
    exact (not_le_of_gt zero_lt_one) apart⟩, continuous_subtypeVal.subtype_mk _⟩

def PaperComparison (A : Type) [AddCommGroup A] (w h n k : ℕ) : Prop :=
  IsIso (((singularHomologyFunctor AddCommGrpCat k).obj
    (AddCommGrpCat.of A)).map (paperInclusion (w:ℝ) (h:ℝ) n))

def offset : ℂ := ⟨1/2,1/2⟩

def shiftAll (n : ℕ) : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) :=
  Homeomorph.addRight (fun _ => offset)

theorem translate_test (w h : ℝ) {n : ℕ} (z : Fin n → ℂ) :
    ((∀ i, (1:ℝ)/2 ≤ (z i).re ∧ (z i).re ≤ w-1/2 ∧
       (1:ℝ)/2 ≤ (z i).im ∧ (z i).im ≤ h-1/2) ∧
     ∀ i j, i ≠ j → 1 ≤ max |(z i).re-(z j).re| |(z i).im-(z j).im|) ↔
       PaperFits w h (shiftAll n z) := by
  have point (i : Fin n) : shiftAll n z i = z i + offset := rfl
  simp only [PaperFits, point, Complex.add_re, Complex.add_im,
    add_sub_add_right_eq_sub, le_max_iff]
  refine and_congr_left' ?_
  apply forall_congr'
  intro i
  change _ ↔ 1 ≤ (z i).re + 1/2 ∧ (z i).re + 1/2 ≤ w ∧
    1 ≤ (z i).im + 1/2 ∧ (z i).im + 1/2 ≤ h
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def boardIso (w h : ℝ) (n : ℕ) :
    TopCat.of (Squares w h n) ≅ TopCat.of (PaperBoard w h n) :=
  TopCat.isoOfHomeo ((shiftAll n).subtype (translate_test w h))

def planeIso (n : ℕ) : TopCat.of (Points n) ≅ TopCat.of (Points n) :=
  TopCat.isoOfHomeo ((shiftAll n).subtype (by
    intro z
    change Function.Injective z ↔ Function.Injective (fun i => z i + offset)
    exact ⟨fun h _ _ e => h (add_right_cancel e), fun h _ _ e => h (congrArg (· + offset) e)⟩))

/-- Commutativity at the level of continuous maps is definitional. -/
theorem same_inclusion (w h : ℝ) (n : ℕ) :
    centres w h n ≫ (planeIso n).hom =
      (boardIso w h n).hom ≫ paperInclusion w h n := rfl

/-- All degrees, all abelian coefficient groups, no vacancy assumption. -/
theorem same_question (A : Type) [AddCommGroup A] (w h n k : ℕ) :
    Comparison A w h n k ↔ PaperComparison A w h n k := by
  let H := (singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of A)
  change IsIso (H.map (centres w h n)) ↔ IsIso (H.map (paperInclusion w h n))
  rw [← isIso_comp_right_iff (H.map (centres w h n)) (H.map (planeIso n).hom),
      ← H.map_comp, same_inclusion, H.map_comp, isIso_comp_left_iff]

#print axioms translate_test
#print axioms same_inclusion
#print axioms same_question
end VacancyReading
