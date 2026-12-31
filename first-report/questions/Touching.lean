import OpenSquares
import PrizeQuestions

/-!
# Why equality is allowed in the two inequalities

The wall test uses one point outside the box if a tile sticks out.
The disjointness test uses the midpoint if two open squares overlap.
-/

namespace OpenSquares

theorem wall_test (z : ℂ) :
    tile z ⊆ box ↔
      1/2 ≤ z.re ∧ z.re ≤ 4 - 1/2 ∧
      1/2 ≤ z.im ∧ z.im ≤ 4 - 1/2 := by
  have inside : z ∈ tile z := by
    change |z.re - z.re| < 1/2 ∧ |z.im - z.im| < 1/2
    norm_num
  constructor
  · intro h
    obtain ⟨x0,x4,y0,y4⟩ := h inside
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra! bad
      let p : ℂ := ⟨(z.re - 1/2)/2, z.im⟩
      have hp : p ∈ tile z := by
        exact ⟨abs_lt.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩, inside.2⟩
      have hm : 0 ≤ (z.re - 1/2)/2 := (h hp).1
      linarith
    · by_contra! bad
      let p : ℂ := ⟨(z.re + 1/2 + 4)/2, z.im⟩
      have hp : p ∈ tile z := by
        exact ⟨abs_lt.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩, inside.2⟩
      have hm : (z.re + 1/2 + 4)/2 ≤ 4 := (h hp).2.1
      linarith
    · by_contra! bad
      let p : ℂ := ⟨z.re, (z.im - 1/2)/2⟩
      have hp : p ∈ tile z := by
        exact ⟨inside.1, abs_lt.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩⟩
      have hm : 0 ≤ (z.im - 1/2)/2 := (h hp).2.2.1
      linarith
    · by_contra! bad
      let p : ℂ := ⟨z.re, (z.im + 1/2 + 4)/2⟩
      have hp : p ∈ tile z := by
        exact ⟨inside.1, abs_lt.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩⟩
      have hm : (z.im + 1/2 + 4)/2 ≤ 4 := (h hp).2.2.2
      linarith
  · rintro ⟨x0,x4,y0,y4⟩ p ⟨hx,hy⟩
    obtain ⟨u,v⟩ := abs_lt.mp hx
    obtain ⟨a,b⟩ := abs_lt.mp hy
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem pair_test (x y : ℂ) :
    Disjoint (tile x) (tile y) ↔ 1 ≤ max |x.re - y.re| |x.im - y.im| := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra! bad
    obtain ⟨hx,hy⟩ := max_lt_iff.mp bad
    obtain ⟨u,v⟩ := abs_lt.mp hx
    obtain ⟨a,b⟩ := abs_lt.mp hy
    let p : ℂ := ⟨(x.re+y.re)/2, (x.im+y.im)/2⟩
    apply h (a:=p)
    · exact ⟨abs_lt.mpr ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩,
             abs_lt.mpr ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩⟩
    · exact ⟨abs_lt.mpr ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩,
             abs_lt.mpr ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩⟩
  · rintro h p ⟨hx,hy⟩ ⟨kx,ky⟩
    obtain ⟨u,v⟩ := abs_lt.mp hx
    obtain ⟨a,b⟩ := abs_lt.mp hy
    obtain ⟨c,d⟩ := abs_lt.mp kx
    obtain ⟨e,f⟩ := abs_lt.mp ky
    apply (not_lt_of_ge h)
    exact max_lt (abs_lt.mpr ⟨by linarith,by linarith⟩)
                 (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- The two spaces have identical membership conditions, before any
topology or homology is computed. -/
theorem fits_iff {n : ℕ} (z : Fin n → ℂ) :
    Fits z ↔
    (∀ i, (1:ℝ)/2 ≤ (z i).re ∧ (z i).re ≤ 4 - 1/2 ∧
          (1:ℝ)/2 ≤ (z i).im ∧ (z i).im ≤ 4 - 1/2) ∧
    ∀ i j, i ≠ j → 1 ≤ max |(z i).re - (z j).re| |(z i).im - (z j).im| := by
  simp only [Fits, wall_test, pair_test]

theorem fits_eq (n : ℕ) : @Fits n = fun z =>
    (∀ i, (1:ℝ)/2 ≤ (z i).re ∧ (z i).re ≤ 4 - 1/2 ∧
          (1:ℝ)/2 ≤ (z i).im ∧ (z i).im ≤ 4 - 1/2) ∧
    ∀ i j, i ≠ j → 1 ≤ max |(z i).re - (z j).re| |(z i).im - (z j).im| :=
  funext fun z => propext (fits_iff z)

open FourByFourQuestion

theorem same_question12 (A : Type) [AddCommGroup A] : Asked 12 A ↔ Q12 A := by
  unfold Asked
  rw [fits_eq]
  exact Iff.rfl

theorem same_question13 (A : Type) [AddCommGroup A] : Asked 13 A ↔ Q13 A := by
  unfold Asked
  rw [fits_eq]
  exact Iff.rfl

#print axioms wall_test
#print axioms pair_test
#print axioms fits_iff
#print axioms same_question12
#print axioms same_question13
end OpenSquares
