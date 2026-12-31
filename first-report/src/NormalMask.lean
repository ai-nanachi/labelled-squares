/- Normal half paths: an edge may not move left across a string of
   independent slides to cancel a backtrack or improve lexicographic order. -/
import MaskCover

namespace FourByFour.Fence
open Schedule
def may (m : Move) : Script → Bool
  | [] => true
  | u::q => if apart u m then decide (ordinal u ≤ ordinal m) && may m q
    else m != opposite u

def admissible (p : Script) : Prop :=
  ∀ (l : Script) (m : Move) (r : Script), p=l++m::r → may m l.reverse=true

def opening (p : Script) (d : Nat) :=
  ∀ i, i<64 → may (step i) p=true → d.testBit i=true

def testMask (i j : Nat) :=
  let u := step i
  let m := step j
  let prior := apart u m && decide (ordinal u ≤ ordinal m)
  let fresh := !apart u m && m != opposite u
  ((row oldMask i).testBit j==prior) && ((row ownMask i).testBit j==fresh)

set_option maxRecDepth 13000 in
set_option maxHeartbeats 6000000 in
theorem masks : (List.range 64).all (fun i => (List.range 64).all (testMask i))=true :=
  by decide +kernel

theorem all_open : opening [] allMask := by
  have f : (List.range 64).all allMask.testBit = true := by decide +kernel
  exact fun i k _ => List.all_eq_true.mp f _ (List.mem_range.mpr k)

theorem update_open {p : Script} {i d : Nat} (u : opening p d) (e : i<64) :
    opening (step i::p) (enable d i) := by
  intro j hj t
  have s := List.all_eq_true.mp (List.all_eq_true.mp masks i (List.mem_range.mpr e))
    j (List.mem_range.mpr hj)
  simp only [testMask,Bool.and_eq_true,beq_iff_eq] at s
  rw [enable,Nat.testBit_or,Nat.testBit_and,s.1,s.2]
  rw [may] at t
  split at t
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
    rw [h,u j hj b,a];rfl
  · rename_i h
    rw [Bool.eq_false_iff.mpr h,t];simp

#print axioms update_open
end FourByFour.Fence
