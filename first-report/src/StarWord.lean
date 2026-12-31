/- The four arms of a single cross. Two labelled tiles shuttle through
   the vacant middle. There are no simultaneous moves. -/
import Obstruction

namespace FourByFour.CrossWord
open FourByFour.Spin

def steps : List Move :=
  [(1,5),(5,6),(9,5),(5,4),(6,5),(5,1),(4,5),(5,9)]

theorem legal : play start steps=some start := by decide +kernel
theorem size : steps.length=8 := rfl

theorem holes : play holeStart (steps.map Prod.swap)=some [6,4,5] := by decide +kernel

theorem winding :
    (pairs start).all (fun p => turns p.1 p.2 steps==0)=true := by decide +kernel

theorem turns_zero {i j : Nat} (hi : i ∈ start) (hj : j ∈ start) (lt : i<j) :
    turns i j steps=0 :=
  eq_of_beq (List.all_eq_true.mp winding _
    (includesPair (by decide +kernel : start.Pairwise (· < ·)) hi hj lt))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
theorem pulled : pull (steps++steps++steps) [(0,false)]=[(0,true)] := by
  decide +kernel

theorem negative (x : V) : cube steps x 0= -x 0 := by
  have h := dot_pull (steps++steps++steps) [(0,false)] x
  rw [pulled,spin_app,spin_app] at h
  change (-x 0) + Tri.z = (cube steps x 0) + Tri.z at h
  have iz (a : Tri) : a + Tri.z = a := by cases a <;> rfl
  rw [iz,iz] at h
  exact h.symm

theorem blocked : ¬H steps [] := by
  intro eq
  let y : V := fun _ => Tri.p
  have e := negative y
  rw [invariant eq] at e
  exact (by decide : Tri.p ≠ -Tri.p) e

#print axioms blocked
end FourByFour.CrossWord
