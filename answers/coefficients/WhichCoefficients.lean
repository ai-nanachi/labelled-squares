import BinaryPart
import GeometricAnswers

/-!
# For which coefficients is the answer yes despite a nonzero kernel?

The group comparison below is the literal open-square predicate.
The homomorphism in the second conjunct takes centres.
Both use the same abelian group A and the same thirteen labels.
-/

noncomputable section
namespace CoefficientTest
open FourByFourQuestion LabelledSquare.AnyGroup BinaryPart

variable (A : Type) [AddCommGroup A]

/-- The splitting in the first report identifies the two groups in
the question with a product and its first factor. -/
theorem groups :
    OpenSquares.Asked 13 A ↔ Nonempty (((Fin 78 → A) × C A) ≃+ (Fin 78 → A)) := by
  rw [OpenSquares.same_question13]
  let source : H₁ A (SF 13) ≃+ ((Fin 78 → A) × C A) :=
    (shiftH A 13).symm.trans (source13 A)
  let target : H₁ A (F 13) ≃+ (Fin 78 → A) := target13 A
  constructor
  · rintro ⟨e⟩
    exact ⟨source.symm.trans (e.trans target)⟩
  · rintro ⟨e⟩
    exact ⟨source.trans (e.trans target.symm)⟩

/-- The kernel is nonzero exactly when doubling fails to cover A. -/
theorem kernel :
    ¬ Function.Injective (onH₁ A 13) ↔ Nontrivial (C A) := by
  rw [injective13]
  constructor
  · intro failure
    obtain ⟨a, ha⟩ := not_forall.mp failure
    exact ⟨⟨reduce A a, 0, fun eq => ha ((reduce_zero A a).mp eq)⟩⟩
  · rintro ⟨x, y, h⟩ all
    have zero (c : C A) : c = 0 := by
      obtain ⟨a, rfl⟩ : ∃ a, reduce A a = c := QuotientAddGroup.mk'_surjective _ c
      exact (reduce_zero A a).mpr (all a)
    exact h ((zero x).trans (zero y).symm)

/-- The full criterion, for arbitrary abelian coefficients. -/
theorem answer :
    (OpenSquares.Asked 13 A ∧ ¬ Function.Injective (onH₁ A 13)) ↔
      (Nontrivial (C A) ∧
       Cardinal.aleph0 ≤ Module.rank (ZMod 2) (V A) ∧
       Module.rank (ZMod 2) (C A) ≤ Module.rank (ZMod 2) (V A)) := by
  rw [groups, kernel]
  exact BinaryPart.criterion A (n := 78) (by decide)

/-- The first question has an affirmative answer for every A. -/
theorem twelve : OpenSquares.Asked 12 A :=
  (OpenSquares.same_question12 A).mpr ⟨iso12 A⟩

/-- The second question, stated without requiring this particular map
to be an isomorphism. The first alternative says that doubling is onto. -/
theorem thirteen :
    OpenSquares.Asked 13 A ↔
      (∀ a : A, ∃ b : A, b + b = a) ∨
      (Cardinal.aleph0 ≤ Module.rank (ZMod 2) (V A) ∧
       Module.rank (ZMod 2) (C A) ≤ Module.rank (ZMod 2) (V A)) := by
  constructor
  · intro iso
    by_cases h : Function.Injective (onH₁ A 13)
    · exact Or.inl ((injective13 A).mp h)
    · exact Or.inr ((answer A).mp ⟨iso,h⟩).2
  · intro cond
    by_cases h : Function.Injective (onH₁ A 13)
    · exact (OpenSquares.same_question13 A).mpr
        ⟨AddEquiv.ofBijective (onH₁ A 13).hom ⟨h,onto13 A⟩⟩
    · have hv := cond.resolve_left fun h' => h ((injective13 A).mpr h')
      exact ((answer A).mpr ⟨(kernel A).mp h, hv⟩).1

#print axioms groups
#print axioms kernel
#print axioms answer
#print axioms twelve
#print axioms thirteen
end CoefficientTest
