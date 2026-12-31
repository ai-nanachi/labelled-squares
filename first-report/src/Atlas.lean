/- A table by occupancy, with sites numbered 0 to 15 in row order.
   Write n,w,b,e,s for north, west, centre, east and south.
   All vacancy triples are in strictly increasing order. -/
import Availability
namespace FourByFour.Schedule

def cornersAt (b : Nat) : List (List Nat) :=
  [[b-4,b-1,b],[b-4,b,b+1],[b-1,b,b+4],[b,b+1,b+4]]

def othersAt (b : Nat) : List (List Nat) :=
  [[b-4,b,b+4],[b-1,b,b+1],
   [b-4,b-1,b+1],[b-4,b-1,b+4],[b-4,b+1,b+4],[b-1,b+1,b+4]]

def twoStarts := [5,6,9,10].flatMap cornersAt
def fourStarts := [5,6,9,10].flatMap othersAt
def keys := twoStarts ++ fourStarts

def matching (v : List Nat) := family.filter (fun u => required u == v)

theorem disjoint_keys : keys.Nodup := by decide +kernel
theorem key_count : twoStarts.length=16 ∧ fourStarts.length=24 := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem no_missing : family.all (fun w => keys.contains (required w))=true := by decide +kernel
theorem two_test : twoStarts.all (fun v => (matching v).length==2)=true := by decide +kernel
theorem four_test : fourStarts.all (fun v => (matching v).length==4)=true := by decide +kernel
#print axioms four_test
end FourByFour.Schedule
