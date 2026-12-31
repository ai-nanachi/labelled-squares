import WithCentres

/-!
# Answers to the two questions

Read the statements in this file next to PrizeQuestions.lean.
Here Q12 and Q13 ask for *some* isomorphism of additive groups.
The induced maps are treated separately.
-/

noncomputable section
open CategoryTheory
namespace FourByFourQuestion

/-- With integer coefficients the first isomorphism exists.
At thirteen labels even an abstract isomorphism is impossible. -/
theorem integer_answers : Q12 ℤ ∧ ¬ Q13 ℤ := by
  refine ⟨⟨iso12 ℤ⟩, ?_⟩
  rintro ⟨e⟩
  exact LabelledSquare.Statement.ordered_answers.2 ⟨(shiftH ℤ 13).trans e⟩

/-- The two inclusion maps, for any abelian coefficient group. -/
theorem inclusion_maps (A : Type) [AddCommGroup A] :
    IsIso (onH₁ A 12) ∧
    Function.Surjective (onH₁ A 13) ∧
    (IsIso (onH₁ A 13) ↔ ∀ a : A, ∃ b : A, b + b = a) := by
  have h : Function.Bijective (onH₁ A 12) := by
    have e : (onH₁ A 12 : H₁ A (SF 12) → H₁ A (F 12)) = iso12 A :=
      funext fun x => (iso12_value A x).symm
    rw [e]
    exact (iso12 A).bijective
  refine ⟨LabelledSquare.AnyGroup.isIso_of_bij _ h, onto13 A, ?_⟩
  rw [← injective13]
  exact ⟨fun h => (ConcreteCategory.bijective_of_isIso _).1,
    fun h => LabelledSquare.AnyGroup.isIso_of_bij _ ⟨h, onto13 A⟩⟩

/-- With rational coefficients both inclusions induce isomorphisms. -/
theorem rational_maps : IsIso (onH₁ ℚ 12) ∧ IsIso (onH₁ ℚ 13) := by
  refine ⟨(inclusion_maps ℚ).1, (inclusion_maps ℚ).2.2.mpr ?_⟩
  exact fun a => ⟨a/2, by linarith⟩

theorem rational_answers : Q12 ℚ ∧ Q13 ℚ := by
  have : IsIso (onH₁ ℚ 13) := rational_maps.2
  exact ⟨⟨iso12 ℚ⟩, ⟨AddEquiv.ofBijective (onH₁ ℚ 13).hom
    (ConcreteCategory.bijective_of_isIso (onH₁ ℚ 13))⟩⟩

/-- In characteristic two the second inclusion has nontrivial kernel. -/
theorem mod_two_maps :
    IsIso (onH₁ (ZMod 2) 12) ∧ ¬ Function.Injective (onH₁ (ZMod 2) 13) := by
  refine ⟨(inclusion_maps _).1, fun h => ?_⟩
  obtain ⟨b,e⟩ := (injective13 _).mp h 1
  exact one_ne_zero (e.symm.trans (LabelledSquare.AnyGroup.two_zero b))

/-- The two abstract comparisons also differ over the field of two elements. -/
theorem mod_two_answers : Q12 (ZMod 2) ∧ ¬ Q13 (ZMod 2) := by
  refine ⟨⟨iso12 (ZMod 2)⟩, ?_⟩
  rintro ⟨e⟩
  obtain ⟨a, _⟩ := LabelledSquare.AnyGroup.characteristic_two.2.2
  let f := a.symm.trans ((shiftH (ZMod 2) 13).trans
    (e.trans (LabelledSquare.AnyGroup.target13 (ZMod 2))))
  have falseSize : Fintype.card (Fin 79 → ZMod 2) = Fintype.card (Fin 78 → ZMod 2) :=
    Fintype.card_congr f.toEquiv
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at falseSize
  exact (by decide +kernel : (2:ℕ)^79 ≠ 2^78) falseSize

open LabelledSquare.Statement in
/-- Complete integer coordinates. The equations fix the actual maps. -/
theorem integer_coordinates :
    (∃ a : H₁ ℤ (SF 12) ≃+ (Fin 66 → ℤ), ∃ b : H₁ ℤ (F 12) ≃+ (Fin 66 → ℤ),
      ∀ x, b (onH₁ ℤ 12 x) = a x) ∧
    (∃ a : H₁ ℤ (SF 13) ≃+ ((Fin 78 → ℤ) × ZMod 2), ∃ b : H₁ ℤ (F 13) ≃+ (Fin 78 → ℤ),
      ∀ x, b (onH₁ ℤ 13 x) = (a x).1) := by
  constructor
  · refine ⟨(iso12 ℤ).trans plane12, plane12, fun x => ?_⟩
    exact congrArg plane12 (iso12_value ℤ x).symm
  · refine ⟨(shiftH ℤ 13).symm.trans LabelledSquare.Classification.H13,
      plane13, fun x => ?_⟩
    rw [changeDomain]
    exact normal13 _

#print axioms integer_answers
#print axioms inclusion_maps
#print axioms rational_maps
#print axioms rational_answers
#print axioms mod_two_maps
#print axioms mod_two_answers
#print axioms integer_coordinates
end FourByFourQuestion
