/- Lift the small exhaustive computations to actual singular homology. -/
import FenceSound
import Summit0
import Summit1
import Summit2
import Summit4
import Summit5

namespace FourByFour.Fence
open Schedule

theorem bound0 : Lower [0,1,2] 12 :=
  lower (limit:=R0.depth) (seed:=R0.seed) (h:=R0.holes) (pages:=R0.pages)
    R0.outside R0.actual models_pass R0.buckets R0.stops

theorem bound1 : Lower [0,1,3] 12 :=
  lower (limit:=R1.depth) (seed:=R1.seed) (h:=R1.holes) (pages:=R1.pages)
    R1.outside R1.actual models_pass R1.buckets R1.stops

theorem bound2 : Lower [0,1,4] 12 :=
  lower (limit:=R2.depth) (seed:=R2.seed) (h:=R2.holes) (pages:=R2.pages)
    R2.outside R2.actual models_pass R2.buckets R2.stops

theorem bound4 : Lower [0,2,5] 12 :=
  lower (limit:=R4.depth) (seed:=R4.seed) (h:=R4.holes) (pages:=R4.pages)
    R4.outside R4.actual models_pass R4.buckets R4.stops

theorem bound5 : Lower [0,2,6] 12 :=
  lower (limit:=R5.depth) (seed:=R5.seed) (h:=R5.holes) (pages:=R5.pages)
    R5.outside R5.actual models_pass R5.buckets R5.stops

#print axioms bound5
end FourByFour.Fence
