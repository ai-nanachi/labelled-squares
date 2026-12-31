/- The residual comparison loops after shortening and taking
   square-board symmetries. The scalar test is checked on each. -/
import Tickets
namespace FourByFour.Fence
def samples : List Schedule.Script := [
  [(1,5),(5,4),(6,5),(10,6),(9,10),(5,9),(4,5),(5,1),(9,5),(10,9),(6,10),(5,6)],
  [(1,2),(5,1),(4,5),(5,9),(1,5),(2,1),(6,2),(5,6),(9,5),(5,4),(6,5),(2,6)],
  [(1,2),(2,6),(6,5),(5,1),(1,2),(2,6),(6,5),(5,1)],
  [(0,1),(1,5),(5,4),(4,0),(0,1),(1,5),(5,4),(4,0)],
  [(0,1),(1,5),(2,1),(3,2),(7,3),(6,7),(2,6),(1,2),(5,1),(1,0),(2,1),(6,2),(7,6),(3,7),(2,3),(1,2)],
  [(0,1),(4,0),(5,4),(6,5),(5,9),(4,5),(0,4),(1,0),(5,1),(9,5),(5,6),(1,5)],
  [(0,1),(4,0),(5,4),(6,5),(10,6),(9,10),(5,9),(4,5),(0,4),(1,0),(5,1),(9,5),(10,9),(6,10),(5,6),(1,5)]]

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
theorem sample0 : neutral [(1,5),(5,4),(6,5),(10,6),(9,10),(5,9),(4,5),(5,1),(9,5),(10,9),(6,10),(5,6)]=true := by decide +kernel
theorem sample1 : neutral [(1,2),(5,1),(4,5),(5,9),(1,5),(2,1),(6,2),(5,6),(9,5),(5,4),(6,5),(2,6)]=true := by decide +kernel
theorem sample2 : neutral [(1,2),(2,6),(6,5),(5,1),(1,2),(2,6),(6,5),(5,1)]=true := by decide +kernel
theorem sample3 : neutral [(0,1),(1,5),(5,4),(4,0),(0,1),(1,5),(5,4),(4,0)]=true := by decide +kernel
theorem sample4 : neutral [(0,1),(1,5),(2,1),(3,2),(7,3),(6,7),(2,6),(1,2),(5,1),(1,0),(2,1),(6,2),(7,6),(3,7),(2,3),(1,2)]=true := by decide +kernel
theorem sample5 : neutral [(0,1),(4,0),(5,4),(6,5),(5,9),(4,5),(0,4),(1,0),(5,1),(9,5),(5,6),(1,5)]=true := by decide +kernel
theorem sample6 : neutral [(0,1),(4,0),(5,4),(6,5),(10,6),(9,10),(5,9),(4,5),(0,4),(1,0),(5,1),(9,5),(10,9),(6,10),(5,6),(1,5)]=true := by decide +kernel

theorem models_pass : samples.all neutral=true := by
  simp only [samples,List.all_cons,sample0,sample1,sample2,sample3,sample4,sample5,sample6,List.all_nil,Bool.and_self]

#print axioms models_pass
end FourByFour.Fence
