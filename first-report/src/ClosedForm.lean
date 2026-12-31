/- A closed formula for the minimum. Its inputs are the labelled
   board and four interior sites. No search table or path data appear
   in the two geometric tests. -/
import DistanceTheorem

namespace FourByFour.Schedule
open FourByFour.Compression

def alongSide (v : Board) (a b : Nat) (w : Board) : Bool :=
  v.contains a && v.contains b && w.any v.contains

/-- Both corners of one side are vacant. The third vacancy lies between
    them or just inside, at distance one from an intervening site. -/
def shortSide (v : Board) : Bool :=
  alongSide v 0 3 [1,2,5,6] || alongSide v 0 12 [4,8,5,9] ||
  alongSide v 3 15 [7,11,6,10] || alongSide v 12 15 [13,14,9,10]

def slideNumber (v : Board) : Nat := if shortSide v then 12 else 8+2*cost v

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem side_cases : triples.all (fun v =>
    (shortSide v == exceptional.contains v) && (!shortSide v || cost v == 3))=true :=
  by decide +kernel

theorem side_info {v : Board} (m : v ∈ triples) :
    shortSide v = exceptional.contains v ∧ (shortSide v = true → cost v=3) := by
  have q := Bool.and_eq_true_iff.mp (List.all_eq_true.mp side_cases _ m)
  exact ⟨eq_of_beq q.1,fun h => by simpa [h] using q.2⟩

theorem closed_formula (o : Origin 13) :
    IsLeast {k | NonzeroKernel o k} (slideNumber (gaps o.home)) := by
  unfold slideNumber
  rw [(side_info (holes_count o)).1]
  exact least_at o

theorem side_saving (o : Origin 13) :
    slideNumber (gaps o.home) + (if shortSide (gaps o.home) then 2 else 0)
      = 8+2*cost (gaps o.home) := by
  unfold slideNumber
  split
  · rename_i h; rw [(side_info (holes_count o)).2 h]
  · rfl

#print axioms closed_formula
#print axioms side_saving
end FourByFour.Schedule
