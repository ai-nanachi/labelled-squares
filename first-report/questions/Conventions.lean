import PrizeQuestions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Conventions that can change the answer

No classification or board calculation is imported. Coordinates are measured
from the lower and left sides of the box. The examples are checks on the
definition in PrizeQuestions.lean.
-/

noncomputable section
namespace FourByFourQuestion

/-- A single centre is allowed on the boundary of the smaller centre box. -/
def wall : SF 1 :=
  ⟨fun _ => ⟨1/2, 7/2⟩, by
    refine ⟨fun _ => by norm_num, ?_⟩
    intro i j h
    exact (h (Subsingleton.elim i j)).elim⟩

/-- One pair of touching squares. -/
def touching : SF 2 :=
  ⟨fun i => ⟨if i = 0 then 1/2 else 3/2, 1/2⟩, by
    constructor
    · intro i; fin_cases i <;> norm_num
    · intro i j ne
      fin_cases i <;> fin_cases j <;> norm_num [max_def, abs_of_nonpos] at *⟩

def swap {n : ℕ} (z : SF n) (π : Equiv.Perm (Fin n)) : SF n :=
  ⟨z.val ∘ π, fun i => z.property.1 (π i),
   fun i j ne => z.property.2 (π i) (π j) (π.injective.ne ne)⟩

theorem labels_matter : swap touching (Equiv.swap 0 1) ≠ touching := by
  intro h
  have e : touching.val 1 = touching.val 0 := by
    simpa [swap] using congrArg (fun p : SF 2 => p.val 0) h
  exact (inclusion 2 touching).property.ne (by decide) e

/-- The diagonal test would pass a Euclidean unit-distance test.
The two square interiors overlap, so their centres cannot lie in SF 2. -/
theorem diagonal :
    (1 : ℝ) < (3/4 : ℝ)^2 + (3/4 : ℝ)^2 ∧
    ¬ ∃ z : SF 2, z.val 0 = Complex.mk (1/2) (1/2) ∧
      z.val 1 = Complex.mk (5/4) (5/4) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨z,a,b⟩
  have h := z.property.2 0 1 (by decide)
  rw [a,b] at h
  norm_num [max_def,abs_of_nonpos] at h

/-- The point target has no wall. This contrasts with the isomorphism
on first homology, which does not require surjectivity on configurations. -/
theorem no_target_wall :
    (∃ z : F 1, z.val 0 = (-2 : ℂ)) ∧
    (¬ ∃ z : SF 1, z.val 0 = (-2 : ℂ)) := by
  refine ⟨⟨⟨fun _ => -2, fun _ _ _ => Subsingleton.elim _ _⟩, rfl⟩, ?_⟩
  rintro ⟨z,e⟩
  have h := (z.property.1 0).1
  rw [e] at h
  norm_num at h

#print axioms wall
#print axioms touching
#print axioms labels_matter
#print axioms diagonal
#print axioms no_target_wall
end FourByFourQuestion
