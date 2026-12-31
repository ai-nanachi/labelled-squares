/- A move records the source and target sites. A site first seen
   as a target has to start empty. We scan before choosing any labels. -/
import Bends
namespace FourByFour.Schedule

def vacant (x : Nat) : Script → Bool
  | [] => false
  | m::w => (x==m.2) || (x != m.1 && vacant x w)

def required (w : Script) := (List.range 16).filter (fun i => vacant i w)
def allowed (w : Script) := (List.range 16).filter (fun i => !vacant i w)
def gaps (s : Board) := (List.range 16).filter (fun i => !(s.contains i))

set_option maxHeartbeats 3000000 in
theorem three : family.all (fun w =>
    (required w).length==3 && (allowed w).length==13)=true := by decide +kernel

end FourByFour.Schedule
