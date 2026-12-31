import Answers
import Touching

/-!
# Answers with the geometric definition

The predicate "Asked" in OpenSquares.lean uses only containment in
the box and disjointness of the open squares. The two equivalences
in Touching.lean transfer the answers without changing coefficients.
-/

namespace OpenSquares

theorem integers : Asked 12 ℤ ∧ ¬ Asked 13 ℤ := by
  rw [same_question12, same_question13]
  exact FourByFourQuestion.integer_answers

theorem rationals : Asked 12 ℚ ∧ Asked 13 ℚ := by
  rw [same_question12, same_question13]
  exact FourByFourQuestion.rational_answers

theorem binary : Asked 12 (ZMod 2) ∧ ¬ Asked 13 (ZMod 2) := by
  rw [same_question12, same_question13]
  exact FourByFourQuestion.mod_two_answers

#print axioms integers
#print axioms rationals
#print axioms binary
end OpenSquares
