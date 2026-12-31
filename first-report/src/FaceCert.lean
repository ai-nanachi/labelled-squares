import Bends
namespace FourByFour.Schedule
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- The clock starts just before, or halfway through, the first passage.
    Each pair of outer sites must be perpendicular about the centre. -/
def starList : List Script :=
  [5,6,9,10].flatMap fun b =>
    let n := near b
    n.flatMap fun a => n.flatMap fun c => n.flatMap fun d => n.flatMap fun e =>
      if a != c && a != d && a != e && c != d && c != e && d != e &&
          bent a c && bent d e then
        [fork a b c d e,startMid (fork a b c d e)]
      else []

theorem into_positions : family.all starList.contains = true := by decide +kernel
theorem from_positions : starList.all family.contains = true := by decide +kernel
theorem size_stars : starList.length=128 := by decide +kernel
theorem unique_stars : starList.Nodup := by decide +kernel

theorem unique : family.Nodup := by decide +kernel

theorem faces_test : (List.range 16).all testFaces=true := by decide +kernel
theorem arms_test : (List.range 16).all testArms=true := by decide +kernel

#print axioms into_positions
#print axioms unique
end FourByFour.Schedule
