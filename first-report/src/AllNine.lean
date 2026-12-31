/- Lift the small exhaustive computations to actual singular homology. -/
import FiveBounds
import Summit3
import Summit6
import Summit7
import Summit8

namespace FourByFour.Fence
open Schedule

theorem bound3 : Lower [0,1,15] 16 :=
  lower (limit:=R3.depth) (seed:=R3.seed) (h:=R3.holes) (pages:=R3.pages)
    R3.outside R3.actual models_pass R3.buckets R3.stops

theorem bound6 : Lower [0,3,12] 18 :=
  lower (limit:=R6.depth) (seed:=R6.seed) (h:=R6.holes) (pages:=R6.pages)
    R6.outside R6.actual models_pass R6.buckets R6.stops

theorem bound7 : Lower [0,5,15] 16 :=
  lower (limit:=R7.depth) (seed:=R7.seed) (h:=R7.holes) (pages:=R7.pages)
    R7.outside R7.actual models_pass R7.buckets R7.stops

theorem bound8 : Lower [0,6,15] 16 :=
  lower (limit:=R8.depth) (seed:=R8.seed) (h:=R8.holes) (pages:=R8.pages)
    R8.outside R8.actual models_pass R8.buckets R8.stops

theorem all_nine : Nine := which_nine.mpr
  ⟨bound0,bound1,bound2,bound3,bound4,bound5,bound6,bound7,bound8⟩

#print axioms all_nine
end FourByFour.Fence
