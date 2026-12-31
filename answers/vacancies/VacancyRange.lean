import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# What does a vacancy threshold assert?

This file imports only Mathlib. It specifies a map, degree, coefficients,
and quantifiers before any proof about moving squares is used.

González, Kahle and Wawrykow, Conjecture 1.7, asks for sufficiency.
Alpert, Kahle and MacPherson, Conjecture 6.2, also asks for necessity.
The coefficient group is an argument. Take ℤ for the statement in F4.
The general sufficient condition is a proposition, not a Lean assumption
or a theorem claimed by this file.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
namespace VacancyReading

/-- Positions of labelled open unit squares, recorded by their centres.
A boundary touch is allowed at the walls and between two tiles. -/
abbrev Squares (w h : ℝ) (n : ℕ) :=
  {z : Fin n → ℂ //
    (∀ i, (1:ℝ)/2 ≤ (z i).re ∧ (z i).re ≤ w-1/2 ∧
          (1:ℝ)/2 ≤ (z i).im ∧ (z i).im ≤ h-1/2) ∧
    ∀ i j, i ≠ j → 1 ≤ max |(z i).re-(z j).re| |(z i).im-(z j).im|}

/-- No wall on the target. Its points remain labelled and distinct. -/
abbrev Points (n : ℕ) := {z : Fin n → ℂ // Function.Injective z}

def centres (w h : ℝ) (n : ℕ) : TopCat.of (Squares w h n) ⟶ TopCat.of (Points n) :=
  TopCat.ofHom ⟨fun z => ⟨z.val, by
    intro i j eq
    by_contra ne
    have apart := z.property.2 i j ne
    simp [eq] at apart
    exact (not_le_of_gt zero_lt_one) apart⟩, continuous_subtypeVal.subtype_mk _⟩

/-- Is the homomorphism induced by the centre map itself an isomorphism? -/
def Comparison (A : Type) [AddCommGroup A] (w h n k : ℕ) : Prop :=
  IsIso (((singularHomologyFunctor AddCommGrpCat k).obj
    (AddCommGrpCat.of A)).map (centres (w:ℝ) (h:ℝ) n))

/-- Addition avoids truncated subtraction on natural numbers. -/
def Enough (w h n k : ℕ) : Prop :=
  n + (k+1)*(k+2) ≤ w*h

/-- This is the vacancy inequality as it appears on the printed page.
Even when n exceeds capacity, neither formulation becomes true. -/
theorem vacancy_count (w h n k : ℕ) :
    Enough w h n k ↔ (k+1)*(k+2) ≤ w*h - n := by
  unfold Enough
  have pos : 0 < (k+1)*(k+2) :=
    Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos (k+1))
  omega

variable (A : Type) [AddCommGroup A]

def Sufficient : Prop :=
  ∀ w h n k : ℕ, h ≤ w → k+2 ≤ h → Enough w h n k → Comparison A w h n k

def ThroughDegree : Prop :=
  ∀ w h n k : ℕ, h ≤ w → k+2 ≤ h → Enough w h n k →
    ∀ i : ℕ, i ≤ k → Comparison A w h n i

def Necessary : Prop :=
  ∀ w h n k : ℕ, k+2 ≤ w → k+2 ≤ h → n ≤ w*h →
    Comparison A w h n k → Enough w h n k

def BothDirections : Prop :=
  ∀ w h n k : ℕ, k+2 ≤ w → k+2 ≤ h → n ≤ w*h →
    (Comparison A w h n k ↔ Enough w h n k)

theorem monotone_budget {w h n i k : ℕ} (le : i ≤ k) (ok : Enough w h n k) :
    Enough w h n i :=
  le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.add_le_add_right le 1) (Nat.add_le_add_right le 2)) n) ok

/-- For the same ordering of the side lengths, the universal claim at
one degree already gives the universal claim through that degree.
This logical equivalence proves neither side in isolation. -/
theorem same_sufficient_question : Sufficient A ↔ ThroughDegree A := by
  constructor
  · intro s w h n k order side space i le
    exact s w h n i order (le_trans (Nat.add_le_add_right le 2) side)
      (monotone_budget le space)
  · intro a w h n k order side space
    exact a w h n k order side space k le_rfl

/-- A nonempty test of the extra arithmetic range. This lemma has no
homological conclusion. Here there are 12 vacancies, while 2 * 6 + 2 = 14. -/
theorem six_by_six :
    Enough 6 6 24 2 ∧ ¬ (24 + 2*6 + 2 ≤ 6*6) := by
  unfold Enough
  decide

#print axioms vacancy_count
#print axioms monotone_budget
#print axioms same_sufficient_question
#print axioms six_by_six
end VacancyReading
