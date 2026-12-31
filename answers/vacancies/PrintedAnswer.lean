import ShiftedCoordinates
import ConverseExample

/-!
# Read the implication in the coordinates of the printed question

This last file uses the comparison with the first report and the two
translation homeomorphisms. No general vacancy theorem is assumed.
-/

noncomputable section
namespace VacancyReading

/-- In the coordinates [1,4] × [1,4], all labels retained. -/
theorem printed_twelve (A : Type) [AddCommGroup A] :
    PaperComparison A 4 4 12 1 ∧ 4*4 - 12 < (1+1)*(1+2 : ℕ) :=
  ⟨(same_question A 4 4 12 1).mp (twelve_squares A).2.2.2, by decide⟩

/-- Even restricting to nonempty, feasible boards, the biconditional in
AKM Conjecture 6.2 fails. The example refutes the implication from
an isomorphism to a lower bound on vacancies. -/
theorem printed_counterexample (A : Type) [AddCommGroup A] :
    ¬ (∀ p q n j : ℕ, 0 < n → n ≤ p*q → j+2 ≤ p → j+2 ≤ q →
      (PaperComparison A p q n j ↔ (j+1)*(j+2) ≤ p*q - n)) := by
  intro both
  obtain ⟨iso, few⟩ := printed_twelve A
  exact (not_le_of_gt few)
    ((both 4 4 12 1 (by decide) (by decide) (by decide) (by decide)).mp iso)

/-- The sufficient direction remains a separate statement. -/
theorem printed_sufficiency_iff (A : Type) [AddCommGroup A] :
    Sufficient A ↔
    ∀ w h n k : ℕ, h ≤ w → k+2 ≤ h → (k+1)*(k+2) ≤ w*h - n →
      PaperComparison A w h n k := by
  simp only [Sufficient, vacancy_count, same_question]

#print axioms printed_twelve
#print axioms printed_counterexample
#print axioms printed_sufficiency_iff
end VacancyReading
