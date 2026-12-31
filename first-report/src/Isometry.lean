/- Two involutions suffice for the symmetries of the board.
   False interchanges the axes. True reverses the first axis. -/
import Schedules

namespace FourByFour.Schedule
def isoSite (g : Bool) (x : Nat) :=
  if x<16 then
    if g then 4*(x/4)+(3-x%4) else 4*(x%4)+x/4
  else x

def isoSet (g : Bool) (v : Board) :=
  (List.range 16).filter fun i => v.contains (isoSite g i)

def applyKeys : List Bool → Board → Board
  | [],v => v
  | g::q,v => applyKeys q (isoSet g v)

theorem site16 (g : Bool) {x : Nat} (h : x<16) : isoSite g x<16 := by
  cases g <;> simp [isoSite,h] <;> omega

theorem invSite (g : Bool) (x : Nat) : isoSite g (isoSite g x)=x := by
  by_cases h : x<16
  · have t : (List.range 16).all (fun i => isoSite g (isoSite g i)==i)=true := by
      cases g <;> decide +kernel
    exact eq_of_beq (List.all_eq_true.mp t x (List.mem_range.mpr h))
  · simp [isoSite,h]

set_option maxHeartbeats 2500000 in
theorem gridAction (g : Bool) : (List.range 16).all (fun i => (List.range 16).all (fun j =>
    !adjacent i j || adjacent (isoSite g i) (isoSite g j)))=true := by
  cases g <;> decide +kernel

end FourByFour.Schedule
