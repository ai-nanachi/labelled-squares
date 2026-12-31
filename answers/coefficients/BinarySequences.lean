import GeometricAnswers

/-!
# An isomorphism that is not the centre map

A coefficient is an infinite binary sequence. We can put 79 sequences
in an array and read the same entries in 78 columns. This reindexing is
invertible. The centre map deletes a column and loses information.
-/

noncomputable section
namespace BinarySequences
open FourByFourQuestion LabelledSquare.AnyGroup

abbrev A := ℕ → ZMod 2

/-- At position k read row k / n and column k % n. -/
def interlace (n : ℕ) [NeZero n] : (Fin n → A) ≃+ A where
  toEquiv := (Equiv.curry (Fin n) ℕ (ZMod 2)).symm.trans
    (((Nat.divModEquiv n).trans (Equiv.prodComm _ _)).symm.arrowCongr (Equiv.refl _))
  map_add' _ _ := rfl

theorem read_entry (n : ℕ) [NeZero n] (f : Fin n → A) (k : ℕ) :
    interlace n f k = f ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ (k / n) := rfl

theorem twice (a : A) : a + a = 0 := by
  funext k
  exact two_zero (a k)

/-- For these coefficients the groups in the question are isomorphic. -/
theorem abstract_yes : OpenSquares.Asked 13 A := by
  rw [OpenSquares.same_question13]
  exact ⟨(shiftH A 13).symm.trans ((flat13 A twice).trans
    ((interlace 79).trans ((interlace 78).symm.trans (target13 A).symm)))⟩

/-- The map induced by taking centres nevertheless has nonzero kernel. -/
theorem centres_not_injective : ¬ Function.Injective (onH₁ A 13) := by
  intro hi
  obtain ⟨b, hb⟩ := (injective13 A).mp hi (fun _ => 1)
  rw [twice] at hb
  exact zero_ne_one (congrFun hb 0 : (0 : ZMod 2) = 1)

#print axioms read_entry
#print axioms twice
#print axioms abstract_yes
#print axioms centres_not_injective
end BinarySequences
