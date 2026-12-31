import Answers

/-!
# One last check against the printed questions

Here is a second way to state the problem. It uses just ordered tuples,
the real and imaginary parts of a *complex difference*, and Mathlib's
singular homology functor. No puzzle definition occurs in "Asked".
Each of the three proofs below is a type check, with no rewriting.
-/

open CategoryTheory AlgebraicTopology
namespace Readback

def Asked (n : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  let S := {z : Fin n → ℂ //
    (∀ i, 1/2 ≤ (z i).re ∧ (z i).re ≤ 4 - 1/2 ∧
          1/2 ≤ (z i).im ∧ (z i).im ≤ 4 - 1/2) ∧
    ∀ i j, i ≠ j →
      1 ≤ max |(z i - z j).re| |(z i - z j).im|}
  let P := {z : Fin n → ℂ // Function.Injective z}
  let H := (singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of A)
  Nonempty (H.obj (TopCat.of S) ≃+ H.obj (TopCat.of P))

theorem integers : Asked 12 ℤ ∧ ¬ Asked 13 ℤ :=
  FourByFourQuestion.integer_answers

theorem rationals : Asked 12 ℚ ∧ Asked 13 ℚ :=
  FourByFourQuestion.rational_answers

theorem binary : Asked 12 (ZMod 2) ∧ ¬ Asked 13 (ZMod 2) :=
  FourByFourQuestion.mod_two_answers

#print axioms integers
#print axioms rationals
#print axioms binary
end Readback
