import PrescribedStart

/-!
# How much separation survives straight interpolation?

All coordinates here are real centre coordinates. Let s run from 0 to 1.
At the current time the pair has a gap of at least 1 on some axis.
At the initial time the pair has a unit gap on an axis on which its
order is still weakly preserved. These axes can be different.
-/

noncomputable section
open scoped unitInterval
namespace FourByFourQuestion.Starts

def mix (s x a : ℝ) := (1-s)*x + s*a

/-- A bound at every interpolation parameter, for any displacement R
and any set of coordinate axes. The large components in the two
estimates need not occur along the same axis. -/
theorem gap_along_chord {D : Type*} {a b x y : D → ℝ} {R : ℝ} (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1)
    (movedX : ∀ d, |x d - a d| ≤ R) (movedY : ∀ d, |y d - b d| ≤ R)
    (now : ∃ d, x d + 1 ≤ y d ∨ y d + 1 ≤ x d)
    (order : (∃ d, a d + 1 ≤ b d ∧ x d ≤ y d) ∨
             (∃ d, b d + 1 ≤ a d ∧ y d ≤ x d)) :
    ∃ d, max s (1 - 2*s*R) ≤ |mix s (x d) (a d) - mix s (y d) (b d)| := by
  rcases le_total s (1 - 2*s*R) with h | h
  · rw [max_eq_right h]
    obtain ⟨d,hxy⟩ := now
    have hX := abs_le.mp (movedX d)
    have hY := abs_le.mp (movedY d)
    refine ⟨d, ?_⟩
    unfold mix
    rcases hxy with hxy | hxy
    · exact le_trans (by linarith only [hxy, mul_le_mul_of_nonneg_left hX.1 hs,
              mul_le_mul_of_nonneg_left hY.2 hs]) (neg_le_abs _)
    · exact le_trans (by linarith only [hxy, mul_le_mul_of_nonneg_left hX.2 hs,
              mul_le_mul_of_nonneg_left hY.1 hs]) (le_abs_self _)
  · rw [max_eq_left h]
    have h0 := sub_nonneg.mpr ht
    rcases order with ⟨d,h1,h2⟩ | ⟨d,h1,h2⟩
    · refine ⟨d, ?_⟩
      unfold mix
      exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h1 hs,
            mul_le_mul_of_nonneg_left h2 h0]) (neg_le_abs _)
    · refine ⟨d, ?_⟩
      unfold mix
      exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h1 hs,
            mul_le_mul_of_nonneg_left h2 h0]) (le_abs_self _)

/-- Uniform in s. No property of the board is needed at this step. -/
theorem constant_gap (R s : ℝ) (hr : 0 ≤ R) :
    1/(2*R+1) ≤ max s (1 - 2*s*R) := by
  have pos : 0 < 2*R+1 := by linarith
  rw [div_le_iff₀ pos]
  linarith only [le_max_right s (1-2*s*R),
    mul_le_mul_of_nonneg_right (le_max_left s (1-2*s*R)) hr]

open FourByFour FourByFour.Compression FourByFour.Schedule
open LabelledSquare hiding SF Board
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Projection

variable (o : Origin 13) {w : Script}

def InterpolationBound (e : play o.home w = some o.home) : Prop :=
  let base := (gridCentres 13 (home (onBoard o.good o.size))).val
  let live := pointLoop (onBoard o.good o.size) e
  ∀ (s t : I) (i j : Fin 13), i ≠ j → ∃ d : Fin 2,
    let z := fun k => (1-(s:ℝ)) * (live t).val k d + (s:ℝ) * base k d
    max (s:ℝ) (1 - 2*(s:ℝ)) ≤ |z i - z j| ∧ (1:ℝ)/3 ≤ |z i - z j|

theorem interpolate_solver (e : play o.home w = some o.home) (small : Bounded o e 1)
    (order : Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
        (pointLoop (onBoard o.good o.size) e)) : InterpolationBound o e := by
  intro s t i j ne
  let base := (gridCentres 13 (home (onBoard o.good o.size))).val
  let live := pointLoop (onBoard o.good o.size) e
  let p := seats o.home o.size
  have whole (k l : Fin 13) (b : Chamber.Before base live k l) :
      ∃ d, base k d + 1 ≤ base l d ∧ (live t).val k d ≤ (live t).val l d := by
    obtain ⟨d,h,ht⟩ := b
    refine ⟨d, ?_, ht t⟩
    change (digit (p k) d : ℝ) + 1/2 < (digit (p l) d : ℝ) + 1/2 at h
    have step : digit (p k) d < digit (p l) d := by
      exact_mod_cast (lt_of_add_lt_add_right h)
    have step' : (digit (p k) d : ℝ) + 1 ≤ digit (p l) d := by
      exact_mod_cast Nat.succ_le_of_lt step
    change (digit (p k) d : ℝ) + 1/2 + 1 ≤ (digit (p l) d : ℝ) + 1/2
    linarith only [step']
  have apart : ∃ d, (live t).val i d + 1 ≤ (live t).val j d ∨
                    (live t).val j d + 1 ≤ (live t).val i d := by
    obtain ⟨d,h⟩ := (stays (onBoard o.good o.size) e t).space.2 i j ne
    change motion p w t i d + 1 ≤ motion p w t j d ∨
      motion p w t j d + 1 ≤ motion p w t i d at h
    refine ⟨d, ?_⟩
    change motion p w t i d + 1/2 + 1 ≤ motion p w t j d + 1/2 ∨
      motion p w t j d + 1/2 + 1 ≤ motion p w t i d + 1/2
    rcases h with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  obtain ⟨d,gap⟩ := gap_along_chord (a:=base i) (b:=base j)
    (x:=(live t).val i) (y:=(live t).val j) (R:=1) s s.2.1 s.2.2
    (small t i) (small t j) apart ((order i j ne).imp (whole i j) (whole j i))
  rw [mul_one] at gap
  have third := constant_gap 1 s zero_le_one
  simp only [mul_one, show (2:ℝ)+1=3 by norm_num] at third
  exact ⟨d,gap,third.trans gap⟩

/-- One and the same word attains the minimum, stays close to its starting
sites and has the advertised clearance throughout straight contraction. -/
theorem shortest_and_clear :
    ∃ (w : List (ℕ × ℕ)) (e : Run o.home w o.home),
    w.length = minimum (holes o.home) ∧
    pathClass o e ≠ 0 ∧ onH₁ ℤ 13 (pathClass o e) = 0 ∧
    IsLeast {k | Attainable o k} w.length ∧
    Bounded o ((run_iff _ _ _).mp e) 1 ∧
    InterpolationBound o ((run_iff _ _ _).mp e) := by
  obtain ⟨w,h,_,len,u,v,m,r,a,_⟩ := all_guarantees o
  let e := (run_iff _ _ _).mpr h
  have cs := pathClass_eq o e
  refine ⟨w,e,len.trans (formula_eq o).symm,?_,?_,?_,r.1,interpolate_solver o h r.1 a⟩
  · rw [cs]
    exact mt (shiftH ℤ 13).map_eq_zero_iff.mp u
  · rw [cs]
    exact (square ℤ 13 (liftClass o h (1:ℤ))).trans v
  · simp only [attainable_iff]
    exact m

#print axioms gap_along_chord
#print axioms constant_gap
#print axioms interpolate_solver
#print axioms shortest_and_clear
end FourByFourQuestion.Starts
