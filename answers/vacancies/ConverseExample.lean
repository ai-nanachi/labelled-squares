import VacancyRange
import Answers

/-!
# A counterexample to the necessary direction

This imports the proved inclusion theorem from the first report.
The general sufficient condition from VacancyRange is never assumed.
-/

noncomputable section
open CategoryTheory
namespace VacancyReading

/-- The degree-one map on the four-by-four board is exactly the map
used in the first report, for every number of tiles. -/
theorem same_map (A : Type) [AddCommGroup A] (n : ℕ) :
    Comparison A 4 4 n 1 ↔ IsIso (FourByFourQuestion.onH₁ A n) :=
  Iff.rfl

/-- The four vacancies are fewer than the proposed six. Nevertheless
the map on first homology is an isomorphism for every abelian group of coefficients. -/
theorem twelve_squares (A : Type) [AddCommGroup A] :
    (1 + 2 ≤ (4:ℕ)) ∧ 12 ≤ 4 * 4 ∧ ¬ Enough 4 4 12 1 ∧ Comparison A 4 4 12 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold Enough
    decide
  · exact (same_map A 12).mpr (FourByFourQuestion.inclusion_maps A).1

theorem not_necessary (A : Type) [AddCommGroup A] : ¬ Necessary A := by
  intro converse
  obtain ⟨side,fit,few,iso⟩ := twelve_squares A
  exact few (converse 4 4 12 1 side side fit iso)

theorem not_both_directions (A : Type) [AddCommGroup A] : ¬ BothDirections A := by
  intro both
  apply not_necessary A
  intro w h n k left right fit
  exact (both w h n k left right fit).mp

/-- The same board with thirteen tiles is also below the proposed
threshold. Over the integers even the two groups are nonisomorphic. -/
theorem thirteen_squares :
    ¬ Enough 4 4 13 1 ∧ ¬ Comparison ℤ 4 4 13 1 ∧ ¬ FourByFourQuestion.Q13 ℤ := by
  refine ⟨?_, ?_, FourByFourQuestion.integer_answers.2⟩
  · unfold Enough
    decide
  intro yes
  have even := (FourByFourQuestion.inclusion_maps ℤ).2.2.mp ((same_map ℤ 13).mp yes)
  obtain ⟨b, hb⟩ := even 1
  omega

/-- For the same thirteen tiles the answer depends on the coefficients. -/
theorem thirteen_iff (A : Type) [AddCommGroup A] :
    Comparison A 4 4 13 1 ↔ ∀ a : A, ∃ b : A, b + b = a :=
  (same_map A 13).trans (FourByFourQuestion.inclusion_maps A).2.2

#print axioms thirteen_iff
#print axioms same_map
#print axioms twelve_squares
#print axioms not_necessary
#print axioms not_both_directions
#print axioms thirteen_squares
end VacancyReading
