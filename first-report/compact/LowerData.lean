import SchedulesData

/- Isometry.lean -/
section FileIsometry
/- Two involutions suffice for the symmetries of the board.
   False interchanges the axes. True reverses the first axis. -/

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
end FileIsometry

/- Ascent.lean -/
section FileAscent
/- A certificate reducing all based lower bounds to nine boards.
   Each row walks to a board with a larger target bound, then
   reflects the axes to identify it with a standard representative. -/

namespace FourByFour.Schedule
abbrev Climb := Board × Script × List Bool
def summits : List Board := [[0,1,2],[0,1,3],[0,1,4],[0,1,15],[0,2,5],[0,2,6],[0,3,12],[0,5,15],[0,6,15]]

def succeeds (z : Climb) : Bool :=
  match play z.1 (z.2.1.map Prod.swap) with
  | none => false
  | some u =>
    let j := applyKeys z.2.2 ((List.range 16).filter u.contains)
    summits.contains j && decide (proposal z.1 + 2*z.2.1.length ≤ proposal j)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def asc0 : List Climb := [
  ([13,14,15],[],[true,false,true,false]),
  ([12,14,15],[],[true,false,true,false]),
  ([12,13,15],[],[false,true,false]),
  ([12,13,14],[],[false,true,false]),
  ([11,14,15],[],[true,false,true]),
  ([11,13,15],[(12,13),(7,11),(3,7)],[true,false,true]),
  ([11,13,14],[(15,11)],[true,false,true,false]),
  ([11,12,15],[(7,11),(3,7)],[true,false,true]),
  ([11,12,14],[(15,14),(7,11),(3,7)],[true,false,true]),
  ([11,12,13],[(7,11),(3,7)],[false,true,false]),
  ([10,14,15],[(11,10)],[true,false,true]),
  ([10,13,15],[],[true,false,true,false]),
  ([10,13,14],[(12,13)],[false,true,false]),
  ([10,12,15],[(6,10),(2,6),(3,2)],[true,false,true]),
  ([10,12,14],[],[false,true,false]),
  ([10,12,13],[(14,10)],[false,true,false]),
  ([10,11,15],[(14,10)],[true,false,true]),
  ([10,11,14],[(15,11),(11,10)],[true,false,true]),
  ([10,11,13],[(15,11)],[true,false,true,false]),
  ([10,11,12],[(7,11),(3,7)],[true,false]),
  ([9,14,15],[(13,9)],[true,false,true,false]),
  ([9,13,15],[],[true,false,true,false]),
  ([9,13,14],[(12,13)],[false,true,false]),
  ([9,12,15],[(5,9),(1,5),(0,1)],[false,true]),
  ([9,12,14],[],[false,true,false]),
  ([9,12,13],[(8,9)],[false,true]),
  ([9,11,15],[(5,9),(1,5),(0,1)],[true,false,true]),
  ([9,11,14],[(15,11),(13,9)],[true,false,true,false]),
  ([9,11,13],[(15,11)],[true,false,true,false]),
  ([9,11,12],[(7,11),(3,7)],[false,true]),
  ([9,10,15],[(13,9)],[true,false,true,false]),
  ([9,10,14],[(8,9),(12,8)],[false,true,false]),
  ([9,10,13],[(14,10),(12,13)],[false,true,false]),
  ([9,10,12],[(14,10)],[false,true,false]),
  ([9,10,11],[(15,11),(13,9)],[true,false,true,false]),
  ([8,14,15],[(4,8),(0,4)],[true,false,true,false]),
  ([8,13,15],[(12,13),(4,8),(0,4)],[false,true]),
  ([8,13,14],[(12,8)],[false,true,false]),
  ([8,12,15],[(4,8),(0,4)],[false,true]),
  ([8,12,14],[(15,14),(4,8),(0,4)],[false,true]),
  ([8,12,13],[],[false,true]),
  ([8,11,15],[(4,8),(0,4)],[true,false,true]),
  ([8,11,14],[(15,14),(4,8),(0,4)],[true,false,true]),
  ([8,11,13],[(12,13),(7,11),(3,7)],[false,true]),
  ([8,11,12],[(7,11),(3,7)],[false,true]),
  ([8,10,15],[(4,8),(0,4)],[true,false,true]),
  ([8,10,14],[(12,8)],[false,true,false]),
  ([8,10,13],[(14,10),(12,8)],[false,true,false]),
  ([8,10,12],[(6,10),(2,6),(3,2)],[false,true]),
  ([8,10,11],[(12,8),(7,11),(3,7)],[true,false]),
  ([8,9,15],[(4,8),(0,4)],[false]),
  ([8,9,14],[(12,8)],[false,true,false]),
  ([8,9,13],[(12,8),(8,9)],[false,true]),
  ([8,9,12],[(13,9)],[false,true]),
  ([8,9,11],[(15,11),(4,8),(0,4)],[false]),
  ([8,9,10],[(14,10),(12,8)],[false,true,false])]

def asc1 : List Climb := [
  ([7,14,15],[(13,14),(12,13),(3,7)],[true,false,true]),
  ([7,13,15],[(12,13),(3,7)],[true,false,true]),
  ([7,13,14],[(15,14),(12,13),(3,7)],[true,false,true]),
  ([7,12,15],[(3,7)],[true,false,true]),
  ([7,12,14],[(15,14),(3,7)],[true,false,true]),
  ([7,12,13],[(3,7)],[false,true,false]),
  ([7,11,15],[],[true,false,true]),
  ([7,11,14],[(15,14)],[true,false,true]),
  ([7,11,13],[(15,11),(12,13),(3,7)],[true,false,true]),
  ([7,11,12],[(15,11),(3,7)],[true,false,true]),
  ([7,10,15],[],[true,false,true]),
  ([7,10,14],[(15,14)],[true,false,true]),
  ([7,10,13],[(12,13),(3,7)],[true,false]),
  ([7,10,12],[(3,7)],[true,false]),
  ([7,10,11],[(3,7)],[true,false]),
  ([7,9,15],[(8,9),(12,8),(3,7)],[true,false,true]),
  ([7,9,14],[(13,14),(12,13),(3,7)],[false,true]),
  ([7,9,13],[(12,13),(3,7)],[false,true]),
  ([7,9,12],[(3,7)],[false,true]),
  ([7,9,11],[(15,11),(8,9),(12,8),(3,7)],[true,false,true]),
  ([7,9,10],[(8,9),(12,8),(3,7)],[true,false]),
  ([7,8,15],[(12,8),(3,7)],[true,false,true]),
  ([7,8,14],[(15,14),(12,8),(3,7)],[true,false,true]),
  ([7,8,13],[(12,13),(3,7)],[false,true]),
  ([7,8,12],[(3,7)],[false,true]),
  ([7,8,11],[(15,11),(12,8),(3,7)],[true,false,true]),
  ([7,8,10],[(12,8),(3,7)],[true,false]),
  ([7,8,9],[(12,8),(3,7)],[false,true]),
  ([6,14,15],[(2,6),(1,2),(0,1)],[true,false,true,false]),
  ([6,13,15],[(12,13),(2,6),(3,2)],[true,false,true]),
  ([6,13,14],[(15,14),(12,13),(2,6),(3,2)],[true,false,true]),
  ([6,12,15],[(2,6),(3,2)],[true,false,true]),
  ([6,12,14],[(15,14),(2,6),(3,2)],[true,false,true]),
  ([6,12,13],[(2,6),(3,2)],[false,true,false]),
  ([6,11,15],[(7,6)],[true,false,true]),
  ([6,11,14],[(15,14),(7,6)],[true,false,true]),
  ([6,11,13],[(12,13),(7,11),(3,7)],[true]),
  ([6,11,12],[(7,11),(3,7)],[true]),
  ([6,10,15],[(7,6)],[true,false,true]),
  ([6,10,14],[(15,14),(7,6)],[true,false,true]),
  ([6,10,13],[(12,13),(2,6),(3,2)],[true,false]),
  ([6,10,12],[(2,6),(3,2)],[true,false]),
  ([6,10,11],[(2,6),(3,2)],[true,false]),
  ([6,9,15],[(5,9),(1,5),(0,1)],[]),
  ([6,9,14],[(15,14),(5,9),(1,5),(0,1)],[]),
  ([6,9,13],[(12,13),(2,6),(3,2)],[false,true]),
  ([6,9,12],[(2,6),(3,2)],[false,true]),
  ([6,9,11],[(15,11),(5,9),(1,5),(0,1)],[]),
  ([6,9,10],[(8,9),(12,8),(2,6),(3,2)],[true,false]),
  ([6,8,15],[(4,8),(0,4)],[]),
  ([6,8,14],[(15,14),(4,8),(0,4)],[]),
  ([6,8,13],[(12,13),(2,6),(3,2)],[false,true]),
  ([6,8,12],[(2,6),(3,2)],[false,true]),
  ([6,8,11],[(15,11),(4,8),(0,4)],[]),
  ([6,8,10],[(12,8),(2,6),(3,2)],[true,false]),
  ([6,8,9],[(12,8),(2,6),(3,2)],[false,true])]

def asc2 : List Climb := [
  ([6,7,15],[],[true,false,true]),
  ([6,7,14],[(15,14)],[true,false,true]),
  ([6,7,13],[(12,13),(3,7)],[true]),
  ([6,7,12],[(3,7)],[true]),
  ([6,7,11],[(3,7)],[true,false]),
  ([6,7,10],[(11,10),(3,7)],[true,false]),
  ([6,7,9],[(8,9),(12,8),(3,7)],[true]),
  ([6,7,8],[(12,8),(3,7)],[true]),
  ([5,14,15],[(1,5),(0,1)],[true,false,true,false]),
  ([5,13,15],[(12,13),(1,5),(0,1)],[false,true]),
  ([5,13,14],[(15,14),(12,13),(1,5),(0,1)],[false,true]),
  ([5,12,15],[(1,5),(0,1)],[false,true]),
  ([5,12,14],[(15,14),(1,5),(0,1)],[false,true]),
  ([5,12,13],[(1,5),(2,1),(3,2)],[false,true,false]),
  ([5,11,15],[(1,5),(0,1)],[true,false,true]),
  ([5,11,14],[(15,14),(1,5),(0,1)],[true,false,true]),
  ([5,11,13],[(12,13),(7,11),(3,7)],[true]),
  ([5,11,12],[(7,11),(3,7)],[true]),
  ([5,10,15],[(1,5),(0,1)],[true,false,true]),
  ([5,10,14],[(15,14),(1,5),(0,1)],[true,false,true]),
  ([5,10,13],[(12,13),(6,10),(2,6),(3,2)],[true]),
  ([5,10,12],[(6,10),(2,6),(3,2)],[true]),
  ([5,10,11],[(15,11),(1,5),(0,1)],[true,false,true]),
  ([5,9,15],[(1,5),(0,1)],[false]),
  ([5,9,14],[(15,14),(1,5),(0,1)],[false]),
  ([5,9,13],[(12,13),(4,5)],[false,true]),
  ([5,9,12],[(4,5)],[false,true]),
  ([5,9,11],[(15,11),(1,5),(0,1)],[false]),
  ([5,9,10],[(11,10),(15,11),(1,5),(0,1)],[false]),
  ([5,8,15],[(4,8),(0,4)],[]),
  ([5,8,14],[(15,14),(4,8),(0,4)],[]),
  ([5,8,13],[(12,13),(4,5)],[false,true]),
  ([5,8,12],[(4,5)],[false,true]),
  ([5,8,11],[(15,11),(4,8),(0,4)],[]),
  ([5,8,10],[(11,10),(15,11),(4,8),(0,4)],[]),
  ([5,8,9],[(1,5),(0,1)],[false]),
  ([5,7,15],[(3,7),(1,5),(0,1)],[true]),
  ([5,7,14],[(13,14),(12,13),(3,7)],[true]),
  ([5,7,13],[(12,13),(3,7)],[true]),
  ([5,7,12],[(3,7)],[true]),
  ([5,7,11],[(15,11),(3,7),(1,5),(0,1)],[true]),
  ([5,7,10],[(9,10),(8,9),(12,8),(3,7)],[true]),
  ([5,7,9],[(8,9),(12,8),(3,7)],[true]),
  ([5,7,8],[(12,8),(3,7)],[true]),
  ([5,6,15],[(1,5),(0,1)],[]),
  ([5,6,14],[(15,14),(1,5),(0,1)],[]),
  ([5,6,13],[(12,13),(2,6),(3,2)],[true]),
  ([5,6,12],[(2,6),(3,2)],[true]),
  ([5,6,11],[(15,11),(1,5),(0,1)],[]),
  ([5,6,10],[(11,10),(15,11),(1,5),(0,1)],[]),
  ([5,6,9],[(8,9),(12,8),(2,6),(3,2)],[true]),
  ([5,6,8],[(12,8),(2,6),(3,2)],[true]),
  ([5,6,7],[(3,7),(1,5)],[true]),
  ([4,14,15],[(0,4)],[true,false,true,false]),
  ([4,13,15],[(12,13),(0,4)],[false,true]),
  ([4,13,14],[(15,14),(12,13),(0,4)],[false,true])]

def asc3 : List Climb := [
  ([4,12,15],[(0,4)],[false,true]),
  ([4,12,14],[(15,14),(0,4)],[false,true]),
  ([4,12,13],[(14,13),(15,14),(0,4)],[false,true]),
  ([4,11,15],[(0,4)],[true,false,true]),
  ([4,11,14],[(15,14),(0,4)],[true,false,true]),
  ([4,11,13],[(15,11),(12,13),(0,4)],[false,true]),
  ([4,11,12],[(15,11),(0,4)],[false,true]),
  ([4,10,15],[(0,4)],[true,false,true]),
  ([4,10,14],[(15,14),(0,4)],[true,false,true]),
  ([4,10,13],[(11,10),(15,11),(12,13),(0,4)],[false,true]),
  ([4,10,12],[(11,10),(15,11),(0,4)],[false,true]),
  ([4,10,11],[(15,11),(0,4)],[true,false,true]),
  ([4,9,15],[(0,4)],[false]),
  ([4,9,14],[(15,14),(0,4)],[false]),
  ([4,9,13],[(12,13)],[false,true]),
  ([4,9,12],[],[false,true]),
  ([4,9,11],[(15,11),(0,4)],[false]),
  ([4,9,10],[(11,10),(15,11),(0,4)],[false]),
  ([4,8,15],[(12,8),(0,4)],[false,true]),
  ([4,8,14],[(15,14),(12,8),(0,4)],[false,true]),
  ([4,8,13],[(12,13)],[false,true]),
  ([4,8,12],[],[false,true]),
  ([4,8,11],[(15,11),(12,8),(0,4)],[false,true]),
  ([4,8,10],[(11,10),(15,11),(12,8),(0,4)],[false,true]),
  ([4,8,9],[(0,4)],[false]),
  ([4,7,15],[(3,7),(0,4)],[true]),
  ([4,7,14],[(15,14),(3,7),(0,4)],[true]),
  ([4,7,13],[(12,13),(3,7),(0,4)],[]),
  ([4,7,12],[(3,7),(0,4)],[]),
  ([4,7,11],[(15,11),(3,7),(0,4)],[true]),
  ([4,7,10],[(11,10),(15,11),(3,7),(0,4)],[true]),
  ([4,7,9],[(8,9),(12,8),(3,7),(0,4)],[]),
  ([4,7,8],[(12,8),(3,7),(0,4)],[]),
  ([4,6,15],[(0,4)],[]),
  ([4,6,14],[(15,14),(0,4)],[]),
  ([4,6,13],[(14,13),(15,14),(0,4)],[]),
  ([4,6,12],[(2,6),(3,2),(0,4)],[]),
  ([4,6,11],[(15,11),(0,4)],[]),
  ([4,6,10],[(11,10),(15,11),(0,4)],[]),
  ([4,6,9],[(10,9),(11,10),(15,11),(0,4)],[]),
  ([4,6,8],[(12,8),(2,6),(3,2),(0,4)],[]),
  ([4,6,7],[(11,7),(15,11),(0,4)],[]),
  ([4,5,15],[(0,4)],[]),
  ([4,5,14],[(15,14),(0,4)],[]),
  ([4,5,13],[(12,13)],[false,true]),
  ([4,5,12],[],[false,true]),
  ([4,5,11],[(15,11),(0,4)],[]),
  ([4,5,10],[(11,10),(15,11),(0,4)],[]),
  ([4,5,9],[(8,9),(0,4)],[false]),
  ([4,5,8],[(0,4)],[false]),
  ([4,5,7],[(11,7),(15,11),(0,4)],[]),
  ([4,5,6],[(2,6),(0,4)],[]),
  ([3,14,15],[(13,14),(12,13)],[true,false,true]),
  ([3,13,15],[(12,13)],[true,false,true]),
  ([3,13,14],[(15,14),(12,13)],[true,false,true]),
  ([3,12,15],[],[true,false,true])]

def asc4 : List Climb := [
  ([3,12,14],[(15,14)],[true,false,true]),
  ([3,12,13],[],[false,true,false]),
  ([3,11,15],[],[true,false,true]),
  ([3,11,14],[(15,11),(13,14),(12,13)],[true,false,true]),
  ([3,11,13],[(15,11),(12,13)],[true,false,true]),
  ([3,11,12],[(15,11)],[true,false,true]),
  ([3,10,15],[(9,10),(8,9),(12,8)],[true,false,true]),
  ([3,10,14],[(13,14),(12,13)],[true,false]),
  ([3,10,13],[(12,13)],[true,false]),
  ([3,10,12],[],[true,false]),
  ([3,10,11],[],[true,false]),
  ([3,9,15],[(8,9),(12,8)],[true,false,true]),
  ([3,9,14],[(13,14),(12,13)],[false,true]),
  ([3,9,13],[(12,13)],[false,true]),
  ([3,9,12],[],[false,true]),
  ([3,9,11],[(15,11),(8,9),(12,8)],[true,false,true]),
  ([3,9,10],[(8,9),(12,8)],[true,false]),
  ([3,8,15],[(12,8)],[true,false,true]),
  ([3,8,14],[(15,14),(12,8)],[true,false,true]),
  ([3,8,13],[(12,13)],[false,true]),
  ([3,8,12],[],[false,true]),
  ([3,8,11],[(15,11),(12,8)],[true,false,true]),
  ([3,8,10],[(12,8)],[true,false]),
  ([3,8,9],[(12,8)],[false,true]),
  ([3,7,15],[],[true,false]),
  ([3,7,14],[(13,14),(12,13)],[true,false]),
  ([3,7,13],[(12,13)],[true,false]),
  ([3,7,12],[],[true,false]),
  ([3,7,11],[],[true,false]),
  ([3,7,10],[(11,10)],[true,false]),
  ([3,7,9],[(8,9),(12,8)],[true,false]),
  ([3,7,8],[(12,8)],[true,false]),
  ([3,6,15],[(2,6),(1,2),(0,1)],[true]),
  ([3,6,14],[(13,14),(12,13)],[true]),
  ([3,6,13],[(12,13)],[true]),
  ([3,6,12],[],[true]),
  ([3,6,11],[],[true,false]),
  ([3,6,10],[(11,10)],[true,false]),
  ([3,6,9],[(8,9),(12,8)],[true]),
  ([3,6,8],[(12,8)],[true]),
  ([3,6,7],[(2,6)],[true]),
  ([3,5,15],[(1,5),(0,1)],[true]),
  ([3,5,14],[(13,14),(12,13)],[true]),
  ([3,5,13],[(12,13)],[true]),
  ([3,5,12],[],[true]),
  ([3,5,11],[(15,11),(1,5),(0,1)],[true]),
  ([3,5,10],[(9,10),(8,9),(12,8)],[true]),
  ([3,5,9],[(8,9),(12,8)],[true]),
  ([3,5,8],[(12,8)],[true]),
  ([3,5,7],[(4,5),(8,4),(12,8)],[true,false]),
  ([3,5,6],[(1,5)],[true]),
  ([3,4,15],[(0,4)],[true]),
  ([3,4,14],[(15,14),(0,4)],[true]),
  ([3,4,13],[(12,13),(0,4)],[]),
  ([3,4,12],[(0,4)],[]),
  ([3,4,11],[(15,11),(0,4)],[true])]

def asc5 : List Climb := [
  ([3,4,10],[(11,10),(15,11),(0,4)],[true]),
  ([3,4,9],[(8,9),(12,8),(0,4)],[]),
  ([3,4,8],[(12,8),(0,4)],[]),
  ([3,4,7],[(8,4),(12,8)],[true,false]),
  ([3,4,6],[(8,4),(12,8)],[true]),
  ([3,4,5],[(8,4),(12,8)],[true]),
  ([2,14,15],[(1,2),(0,1)],[true,false,true,false]),
  ([2,13,15],[(12,13),(3,2)],[true,false,true]),
  ([2,13,14],[(15,14),(12,13),(3,2)],[true,false,true]),
  ([2,12,15],[(3,2)],[true,false,true]),
  ([2,12,14],[(15,14),(3,2)],[true,false,true]),
  ([2,12,13],[(3,2)],[false,true,false]),
  ([2,11,15],[(1,2),(0,1)],[true,false,true]),
  ([2,11,14],[(15,14),(1,2),(0,1)],[true,false,true]),
  ([2,11,13],[(15,11),(12,13),(3,2)],[true,false,true]),
  ([2,11,12],[(15,11),(3,2)],[true,false,true]),
  ([2,10,15],[(1,2),(0,1)],[true,false,true]),
  ([2,10,14],[(13,14),(12,13),(3,2)],[true,false]),
  ([2,10,13],[(12,13),(3,2)],[true,false]),
  ([2,10,12],[(3,2)],[true,false]),
  ([2,10,11],[(3,2)],[true,false]),
  ([2,9,15],[(1,2),(0,1)],[false]),
  ([2,9,14],[(15,14),(1,2),(0,1)],[false]),
  ([2,9,13],[(12,13),(3,2)],[false,true]),
  ([2,9,12],[(3,2)],[false,true]),
  ([2,9,11],[(15,11),(1,2),(0,1)],[false]),
  ([2,9,10],[(8,9),(12,8),(3,2)],[true,false]),
  ([2,8,15],[(12,8),(3,2)],[true,false,true]),
  ([2,8,14],[(15,14),(12,8),(3,2)],[true,false,true]),
  ([2,8,13],[(12,13),(3,2)],[false,true]),
  ([2,8,12],[(3,2)],[false,true]),
  ([2,8,11],[(15,11),(12,8),(3,2)],[true,false,true]),
  ([2,8,10],[(12,8),(3,2)],[true,false]),
  ([2,8,9],[(12,8),(3,2)],[false,true]),
  ([2,7,15],[(3,7),(1,2),(0,1)],[true]),
  ([2,7,14],[(13,14),(12,13),(3,7)],[true]),
  ([2,7,13],[(12,13),(3,7)],[true]),
  ([2,7,12],[(3,7)],[true]),
  ([2,7,11],[(3,2)],[true,false]),
  ([2,7,10],[(11,10),(3,2)],[true,false]),
  ([2,7,9],[(8,9),(12,8),(3,7)],[true]),
  ([2,7,8],[(12,8),(3,7)],[true]),
  ([2,6,15],[(1,2),(0,1)],[]),
  ([2,6,14],[(15,14),(1,2),(0,1)],[]),
  ([2,6,13],[(12,13),(3,2)],[true]),
  ([2,6,12],[(3,2)],[true]),
  ([2,6,11],[(3,2)],[true,false]),
  ([2,6,10],[(11,10),(3,2)],[true,false]),
  ([2,6,9],[(8,9),(12,8),(3,2)],[true]),
  ([2,6,8],[(12,8),(3,2)],[true]),
  ([2,6,7],[(3,2),(2,6)],[true]),
  ([2,5,15],[(1,2),(0,1)],[]),
  ([2,5,14],[(15,14),(1,2),(0,1)],[]),
  ([2,5,13],[(12,13),(3,2)],[true]),
  ([2,5,12],[(3,2)],[true]),
  ([2,5,11],[(15,11),(1,2),(0,1)],[])]

def asc6 : List Climb := [
  ([2,5,10],[(11,10),(15,11),(1,2),(0,1)],[]),
  ([2,5,9],[(8,9),(12,8),(3,2)],[true]),
  ([2,5,8],[(12,8),(3,2)],[true]),
  ([2,5,7],[(3,7),(1,5)],[true]),
  ([2,5,6],[(1,5),(0,1)],[]),
  ([2,4,15],[(3,2),(0,4)],[true]),
  ([2,4,14],[(15,14),(3,2),(0,4)],[true]),
  ([2,4,13],[(12,13),(3,2),(0,4)],[]),
  ([2,4,12],[(3,2),(0,4)],[]),
  ([2,4,11],[(15,11),(3,2),(0,4)],[true]),
  ([2,4,10],[(11,10),(15,11),(3,2),(0,4)],[true]),
  ([2,4,9],[(8,9),(12,8),(3,2),(0,4)],[]),
  ([2,4,8],[(12,8),(3,2),(0,4)],[]),
  ([2,4,7],[(8,4),(12,8),(3,7)],[true]),
  ([2,4,6],[(0,4)],[]),
  ([2,4,5],[(0,4)],[]),
  ([2,3,15],[(1,2),(0,1)],[true]),
  ([2,3,14],[(13,14),(12,13)],[true]),
  ([2,3,13],[(12,13)],[true]),
  ([2,3,12],[],[true]),
  ([2,3,11],[(15,11),(1,2),(0,1)],[true]),
  ([2,3,10],[(9,10),(8,9),(12,8)],[true]),
  ([2,3,9],[(8,9),(12,8)],[true]),
  ([2,3,8],[(12,8)],[true]),
  ([2,3,7],[],[true]),
  ([2,3,6],[(7,6)],[true]),
  ([2,3,5],[(1,5)],[true]),
  ([2,3,4],[(8,4),(12,8)],[true]),
  ([1,14,15],[(0,1)],[true,false,true,false]),
  ([1,13,15],[(12,13),(0,1)],[false,true]),
  ([1,13,14],[(15,14),(12,13),(0,1)],[false,true]),
  ([1,12,15],[(0,1)],[false,true]),
  ([1,12,14],[(15,14),(0,1)],[false,true]),
  ([1,12,13],[(2,1),(3,2)],[false,true,false]),
  ([1,11,15],[(0,1)],[true,false,true]),
  ([1,11,14],[(15,14),(0,1)],[true,false,true]),
  ([1,11,13],[(15,11),(12,13),(0,1)],[false,true]),
  ([1,11,12],[(15,11),(0,1)],[false,true]),
  ([1,10,15],[(0,1)],[true,false,true]),
  ([1,10,14],[(15,14),(0,1)],[true,false,true]),
  ([1,10,13],[(12,13),(2,1),(3,2)],[true,false]),
  ([1,10,12],[(2,1),(3,2)],[true,false]),
  ([1,10,11],[(15,11),(0,1)],[true,false,true]),
  ([1,9,15],[(0,1)],[false]),
  ([1,9,14],[(15,14),(0,1)],[false]),
  ([1,9,13],[(14,13),(15,14),(0,1)],[false]),
  ([1,9,12],[(2,1),(3,2)],[false,true]),
  ([1,9,11],[(15,11),(0,1)],[false]),
  ([1,9,10],[(11,10),(15,11),(0,1)],[false]),
  ([1,8,15],[(12,8),(0,1)],[false,true]),
  ([1,8,14],[(15,14),(12,8),(0,1)],[false,true]),
  ([1,8,13],[(12,13),(2,1),(3,2)],[false,true]),
  ([1,8,12],[(2,1),(3,2)],[false,true]),
  ([1,8,11],[(15,11),(12,8),(0,1)],[false,true]),
  ([1,8,10],[(12,8),(2,1),(3,2)],[true,false]),
  ([1,8,9],[(0,1)],[false])]

def asc7 : List Climb := [
  ([1,7,15],[(3,7),(0,1)],[true]),
  ([1,7,14],[(15,14),(3,7),(0,1)],[true]),
  ([1,7,13],[(12,13),(3,7),(0,1)],[]),
  ([1,7,12],[(3,7),(0,1)],[]),
  ([1,7,11],[(15,11),(3,7),(0,1)],[true]),
  ([1,7,10],[(11,10),(15,11),(3,7),(0,1)],[true]),
  ([1,7,9],[(8,9),(12,8),(3,7),(0,1)],[]),
  ([1,7,8],[(12,8),(3,7),(0,1)],[]),
  ([1,6,15],[(0,1)],[]),
  ([1,6,14],[(15,14),(0,1)],[]),
  ([1,6,13],[(14,13),(15,14),(0,1)],[]),
  ([1,6,12],[(2,6),(3,2),(0,1)],[]),
  ([1,6,11],[(15,11),(0,1)],[]),
  ([1,6,10],[(11,10),(15,11),(0,1)],[]),
  ([1,6,9],[(10,9),(11,10),(15,11),(0,1)],[]),
  ([1,6,8],[(12,8),(2,6),(3,2),(0,1)],[]),
  ([1,6,7],[(3,7)],[true]),
  ([1,5,15],[(0,1)],[]),
  ([1,5,14],[(15,14),(0,1)],[]),
  ([1,5,13],[(14,13),(15,14),(0,1)],[]),
  ([1,5,12],[(2,1),(3,2)],[true]),
  ([1,5,11],[(15,11),(0,1)],[]),
  ([1,5,10],[(11,10),(15,11),(0,1)],[]),
  ([1,5,9],[(8,9),(0,1)],[false]),
  ([1,5,8],[(0,1)],[false]),
  ([1,5,7],[(3,7)],[true]),
  ([1,5,6],[(2,6),(0,1)],[]),
  ([1,4,15],[(0,4)],[]),
  ([1,4,14],[(15,14),(0,4)],[]),
  ([1,4,13],[(14,13),(15,14),(0,4)],[]),
  ([1,4,12],[(2,1),(3,2),(0,4)],[]),
  ([1,4,11],[(15,11),(0,4)],[]),
  ([1,4,10],[(11,10),(15,11),(0,4)],[]),
  ([1,4,9],[(8,9),(0,1)],[false]),
  ([1,4,8],[(0,1)],[false]),
  ([1,4,7],[(11,7),(15,11),(0,4)],[]),
  ([1,4,6],[(2,6),(0,4)],[]),
  ([1,4,5],[(0,1),(1,5)],[]),
  ([1,3,15],[(0,1)],[true]),
  ([1,3,14],[(15,14),(0,1)],[true]),
  ([1,3,13],[(12,13),(0,1)],[]),
  ([1,3,12],[(0,1)],[]),
  ([1,3,11],[(15,11),(0,1)],[true]),
  ([1,3,10],[(11,10),(15,11),(0,1)],[true]),
  ([1,3,9],[(8,9),(12,8),(0,1)],[]),
  ([1,3,8],[(12,8),(0,1)],[]),
  ([1,3,7],[(11,7),(15,11),(0,1)],[true]),
  ([1,3,6],[],[true]),
  ([1,3,5],[],[true]),
  ([1,3,4],[(8,4),(12,8),(0,1)],[]),
  ([1,2,15],[(3,2),(0,1)],[true]),
  ([1,2,14],[(15,14),(3,2),(0,1)],[true]),
  ([1,2,13],[(12,13),(3,2),(0,1)],[]),
  ([1,2,12],[(3,2),(0,1)],[]),
  ([1,2,11],[(15,11),(3,2),(0,1)],[true]),
  ([1,2,10],[(11,10),(15,11),(3,2),(0,1)],[true])]

def asc8 : List Climb := [
  ([1,2,9],[(8,9),(12,8),(3,2),(0,1)],[]),
  ([1,2,8],[(12,8),(3,2),(0,1)],[]),
  ([1,2,7],[(3,7)],[true]),
  ([1,2,6],[(0,1)],[]),
  ([1,2,5],[(0,1)],[]),
  ([1,2,4],[(0,4)],[]),
  ([1,2,3],[],[true]),
  ([0,14,15],[],[true,false,true,false]),
  ([0,13,15],[(12,13)],[false,true]),
  ([0,13,14],[(15,14),(12,13)],[false,true]),
  ([0,12,15],[],[false,true]),
  ([0,12,14],[(15,14)],[false,true]),
  ([0,12,13],[(14,13),(15,14)],[false,true]),
  ([0,11,15],[],[true,false,true]),
  ([0,11,14],[(15,14)],[true,false,true]),
  ([0,11,13],[(15,11),(12,13)],[false,true]),
  ([0,11,12],[(15,11)],[false,true]),
  ([0,10,15],[],[true,false,true]),
  ([0,10,14],[(15,14)],[true,false,true]),
  ([0,10,13],[(11,10),(15,11),(12,13)],[false,true]),
  ([0,10,12],[(11,10),(15,11)],[false,true]),
  ([0,10,11],[(15,11)],[true,false,true]),
  ([0,9,15],[],[false]),
  ([0,9,14],[(15,14)],[false]),
  ([0,9,13],[(14,13),(15,14)],[false]),
  ([0,9,12],[(10,9),(11,10),(15,11)],[false,true]),
  ([0,9,11],[(15,11)],[false]),
  ([0,9,10],[(11,10),(15,11)],[false]),
  ([0,8,15],[(12,8)],[false,true]),
  ([0,8,14],[(15,14),(12,8)],[false,true]),
  ([0,8,13],[(14,13),(15,14),(12,8)],[false,true]),
  ([0,8,12],[],[false,true]),
  ([0,8,11],[(15,11),(12,8)],[false,true]),
  ([0,8,10],[(11,10),(15,11),(12,8)],[false,true]),
  ([0,8,9],[],[false]),
  ([0,7,15],[(3,7)],[true]),
  ([0,7,14],[(15,14),(3,7)],[true]),
  ([0,7,13],[(12,13),(3,7)],[]),
  ([0,7,12],[(3,7)],[]),
  ([0,7,11],[(15,11),(3,7)],[true]),
  ([0,7,10],[(11,10),(15,11),(3,7)],[true]),
  ([0,7,9],[(8,9),(12,8),(3,7)],[]),
  ([0,7,8],[(12,8),(3,7)],[]),
  ([0,6,15],[],[]),
  ([0,6,14],[(15,14)],[]),
  ([0,6,13],[(14,13),(15,14)],[]),
  ([0,6,12],[(2,6),(3,2)],[]),
  ([0,6,11],[(15,11)],[]),
  ([0,6,10],[(11,10),(15,11)],[]),
  ([0,6,9],[(10,9),(11,10),(15,11)],[]),
  ([0,6,8],[(12,8),(2,6),(3,2)],[]),
  ([0,6,7],[(11,7),(15,11)],[]),
  ([0,5,15],[],[]),
  ([0,5,14],[(15,14)],[]),
  ([0,5,13],[(14,13),(15,14)],[]),
  ([0,5,12],[(1,5),(2,1),(3,2)],[])]

def asc9 : List Climb := [
  ([0,5,11],[(15,11)],[]),
  ([0,5,10],[(11,10),(15,11)],[]),
  ([0,5,9],[(8,9)],[false]),
  ([0,5,8],[],[false]),
  ([0,5,7],[(11,7),(15,11)],[]),
  ([0,5,6],[(2,6)],[]),
  ([0,4,15],[],[false]),
  ([0,4,14],[(15,14)],[false]),
  ([0,4,13],[(14,13),(15,14)],[false]),
  ([0,4,12],[],[false]),
  ([0,4,11],[(15,11)],[false]),
  ([0,4,10],[(11,10),(15,11)],[false]),
  ([0,4,9],[(8,9)],[false]),
  ([0,4,8],[],[false]),
  ([0,4,7],[(11,7),(15,11)],[false]),
  ([0,4,6],[(7,6),(11,7),(15,11)],[false]),
  ([0,4,5],[(1,5)],[]),
  ([0,3,15],[],[true]),
  ([0,3,14],[(15,14)],[true]),
  ([0,3,13],[(12,13)],[]),
  ([0,3,12],[],[]),
  ([0,3,11],[(15,11)],[true]),
  ([0,3,10],[(11,10),(15,11)],[true]),
  ([0,3,9],[(8,9),(12,8)],[]),
  ([0,3,8],[(12,8)],[]),
  ([0,3,7],[(11,7),(15,11)],[true]),
  ([0,3,6],[(7,6),(11,7),(15,11)],[true]),
  ([0,3,5],[(4,5),(8,4),(12,8)],[]),
  ([0,3,4],[(8,4),(12,8)],[]),
  ([0,2,15],[(3,2)],[true]),
  ([0,2,14],[(15,14),(3,2)],[true]),
  ([0,2,13],[(12,13),(3,2)],[]),
  ([0,2,12],[(3,2)],[]),
  ([0,2,11],[(15,11),(3,2)],[true]),
  ([0,2,10],[(11,10),(15,11),(3,2)],[true]),
  ([0,2,9],[(8,9),(12,8),(3,2)],[]),
  ([0,2,8],[(12,8),(3,2)],[]),
  ([0,2,7],[(11,7),(15,11),(3,2)],[true]),
  ([0,2,6],[],[]),
  ([0,2,5],[],[]),
  ([0,2,4],[(8,4),(12,8),(3,2)],[]),
  ([0,2,3],[],[true]),
  ([0,1,15],[],[]),
  ([0,1,14],[(15,14)],[]),
  ([0,1,13],[(14,13),(15,14)],[]),
  ([0,1,12],[(2,1),(3,2)],[]),
  ([0,1,11],[(15,11)],[]),
  ([0,1,10],[(11,10),(15,11)],[]),
  ([0,1,9],[(10,9),(11,10),(15,11)],[]),
  ([0,1,8],[(12,8),(2,1),(3,2)],[]),
  ([0,1,7],[(11,7),(15,11)],[]),
  ([0,1,6],[(2,6)],[]),
  ([0,1,5],[(4,5)],[]),
  ([0,1,4],[],[]),
  ([0,1,3],[],[]),
  ([0,1,2],[],[])]

def climbs := asc0 ++ asc1 ++ asc2 ++ asc3 ++ asc4 ++ asc5 ++ asc6 ++ asc7 ++ asc8 ++ asc9

theorem ascChecked0 : asc0.all succeeds=true := by decide +kernel
theorem ascChecked1 : asc1.all succeeds=true := by decide +kernel
theorem ascChecked2 : asc2.all succeeds=true := by decide +kernel
theorem ascChecked3 : asc3.all succeeds=true := by decide +kernel
theorem ascChecked4 : asc4.all succeeds=true := by decide +kernel
theorem ascChecked5 : asc5.all succeeds=true := by decide +kernel
theorem ascChecked6 : asc6.all succeeds=true := by decide +kernel
theorem ascChecked7 : asc7.all succeeds=true := by decide +kernel
theorem ascChecked8 : asc8.all succeeds=true := by decide +kernel
theorem ascChecked9 : asc9.all succeeds=true := by decide +kernel

theorem all_climbs : climbs.all succeeds=true := by
  simp only [climbs,List.all_append,
    ascChecked0,ascChecked1,ascChecked2,ascChecked3,ascChecked4,
    ascChecked5,ascChecked6,ascChecked7,ascChecked8,ascChecked9,Bool.and_self]

#print axioms all_climbs
end FourByFour.Schedule
end FileAscent

/- TreeMoves.lean -/
section FileTreeMoves
/- A finite search over ordered, labelled half-words. Bit i in the
   low sixteen places of h indicates a vacancy. A move is coded by
   its source (low four bits) and direction (up, left, right, down). -/
namespace FourByFour.Fence
open Schedule

def src (a : Nat) := a%16
def dst (a : Nat) :=
  let x := a%16
  let d := a/16
  if d=0 then x-4 else if d=1 then x-1 else if d=2 then x+1 else x+4

def step (a : Nat) : Move := (src a,dst a)
def ordinal (m : Move) := 16*m.1+m.2
def index (m : Move) :=
  m.1 + if m.2+4=m.1 then 0 else
    if m.2+1=m.1 then 16 else if m.2=m.1+1 then 32 else 48

def shifts (h : Nat) : Nat :=
  let s := h ^^^ 65535
  ((h <<< 4) &&& s) |||
  (((h <<< 1) &&& 0xEEEE &&& s) <<< 16) |||
  (((h >>> 1) &&& 0x7777 &&& s) <<< 32) |||
  (((h >>> 4) &&& s) <<< 48)

def goHoles (h i : Nat) := (h ^^^ (1 <<< src i)) ^^^ (1 <<< dst i)

def goTiles (b i : Nat) :=
  let l := 4 * src i
  let x := (b >>> l) &&& 15
  (b ^^^ (x <<< l)) ||| (x <<< (4*dst i))

def allMask : Nat := 0xffffffffffffffff
def oldMask : Nat := 0x8000800000008000c000c0008000c000e0006000c000e0007000300060007000b80098003000b800dc00cc009800dc00ee00e600cc00ee00f700f300e6007700fb80f980f300bb80fdc0fcc0f980ddc0fee0fe60fcc0eee0ff70ff30fe60f770ffb8ff98ff30fbb8ffdcffccff98fddcffeeffe6ffccfee0000000000000000000000000000000008000800000008000c000c0008000c000e000e000c0006000f000f000e0003000f800f800f0009800fc00fc00f800cc00fe00fe00fc00e600ff00ff00fe00f300ff80ff80ff00f980ffc0ffc0ff80fcc0ffe0ffe0ffc0fe60fff0fff0ffe0ff30fff8fff8fff0ff98fffcfffcfff8ffc000000000000000008000800000008000c000c0008000c000e000e000c0006000f000f000e0003000f800f800f0009800fc00fc00f800cc00fe00fe00fc00e600ff00ff00fe00f300ff80ff80ff00f980ffc0ffc0ff80fcc0ffe0ffe0ffc0fe60fff0fff0ffe0ff30fff8fff8fff0ff98fffcfffcfff8ffc0fffefffefffcffe000000000000000008000800000008000c000c0008000c000e000e000c000e000f000f000e0007000f800f800f000b800fc00fc00f800dc00fe00fe00fc00ee00ff00ff00fe00f700ff80ff80ff00fb80ffc0ffc0ff80fdc0ffe0ffe0ffc0fee0fff0fff0ffe0ff60fff8fff8fff0ffa0fffcfffcfff8ffc0fffefffefffcffe0
def ownMask : Nat := 0x8800c0008000800044006000c0004000220030006000200011009800300010008880cc009800080044406600cc0004002220330066000200111019803300010008880cc019808080044406600cc0404002220330066020200111019803301010008800cc019808080044006600cc04040022003300660202001100190033010f9800c00080008000cc00e0004000c00066007000a0006000330038005000300019801c00280098000cc00e001400cc00066007000a0066000330038005003300019801c00280198000cc00e001400cc00066007000a0066000330038005003300019001c00280198000c000e001400cc00060007000a0066000300030005003dcc00a000c000c00066005000e0006000330028007000300019801400380098000cc00a001c00cc00066005000e0066000330028007003300019801400380198000cc00a001c00cc00066005000e0066000330028007003300019001400380198000c000a001c00cc00060005000e0066000300020007003f000100010002001e8080cc009800880040406600cc0044002020330066002200101019803300110008080cc019808880040406600cc0444002020330066022200101019803301110008000cc019808880040006600cc04440020003300660222001000190033011f0009000d001b009f00050007000f005f000300020007003f000100010002001e

def row (x i : Nat) := (x >>> (64*i)) &&& allMask

def enable (d i : Nat) := (d &&& row oldMask i) ||| row ownMask i

def traverse (test : Nat → Bool) : Nat → Nat → Bool
  | 0,n => n==0
  | k+1,n =>
    if n=0 then true else
    let i := n.log2
    test i && traverse test k (n ^^^ (1 <<< i))

def search (ok : Nat → Nat → Script → Bool) : Nat → Nat → Nat → Nat → Script → Bool
  | 0,b,_,_,w => ok 0 b w
  | k+1,b,h,d,w =>
    ok (k+1) b w && traverse (fun i =>
      search ok k (goTiles b i) (goHoles h i) (enable d i) (step i::w)) 12 (shifts h &&& d)

end FourByFour.Fence
end FileTreeMoves

/- MaskCover.lean -/
section FileMaskCover
/- The masks used by the normal search are entirely checked tables.
   No injectivity of the directory or assumption on its distribution
   will be needed. -/
namespace FourByFour.Fence
open Schedule

variable {h i j t d : Nat} {m : Move}

theorem index_data (a : adjacent m.1 m.2=true) :
    index m<64 ∧ src (index m)=m.1 ∧ dst (index m)=m.2 := by
  have v : (List.range 16).all fun x => (List.range 16).all fun y =>
      !adjacent x y || (index (x,y)<64 && step (index (x,y))==(x,y)) := by
    decide +kernel
  have k : m.1<16 ∧ m.2<16 := by
    simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at a;exact a.1
  have g := List.all_eq_true.mp (List.all_eq_true.mp v m.1 (List.mem_range.mpr k.1))
    m.2 (List.mem_range.mpr k.2)
  simpa only [a,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,step,Prod.mk.injEq] using g

theorem recovers (a : adjacent m.1 m.2=true) : step (index m)=m :=
  Prod.ext (index_data a).2.1 (index_data a).2.2

theorem oneBit (a k : Nat) : (1 <<< a : Nat).testBit k = decide (a=k) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

theorem selected {f : Nat → Bool} (r : traverse f t h=true) (p : h.testBit i=true) :
    f i=true := by
  induction t generalizing h with
  | zero =>
    rw [traverse,beq_iff_eq] at r
    simp [r] at p
  | succ t ih =>
    by_cases k : h=0
    · simp [k] at p
    rw [traverse,ite_eq_right k,Bool.and_eq_true] at r
    by_cases a : h.log2=i
    · exact a ▸ r.1
    exact ih r.2 (by rw [Nat.testBit_xor,oneBit,decide_eq_false a,p];rfl)

theorem east_mask (a : i<16) (b : i%4<3) : (0x7777:Nat).testBit i=true := by
  have c : (List.range 16).all (fun j => (j%4≥3 || (0x7777:Nat).testBit j)) := by
    decide +kernel
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp c i (List.mem_range.mpr a))).resolve_left
    (fun h => (Nat.not_le.mpr b) (of_decide_eq_true h))

theorem west_mask (a : i<16) (b : 0<i%4) : (0xEEEE:Nat).testBit i=true := by
  have c : (List.range 16).all (fun j => (j%4==0 || (0xEEEE:Nat).testBit j)) := by
    decide +kernel
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp c i (List.mem_range.mpr a))).resolve_left
    (fun h => (Nat.ne_of_gt b) (eq_of_beq h))

theorem step_included (e : adjacent m.1 m.2=true)
    (a : h.testBit m.1=false) (b : h.testBit m.2=true) :
    (shifts h).testBit (index m)=true := by
  obtain ⟨x,y⟩ := m
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq] at e
  simp only at a b
  have c : (65535:Nat).testBit x=true := by
    have z : (List.range 16).all (65535:Nat).testBit := by decide +kernel
    exact List.all_eq_true.mp z _ (List.mem_range.mpr e.1.1)
  have u : (h ^^^ 65535).testBit x=true := by rw [Nat.testBit_xor,a,c];rfl
  rw [shifts,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,
    Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
  obtain ⟨⟨i,j⟩,v⟩ := e
  rcases v with (⟨t,p|p⟩|p)|p
  · left;right
    have z : index (x,y)=x+32 := by simp only [index];split <;> (try split) <;> (try split) <;> omega
    rw [z,Nat.testBit_shiftLeft,show x+32-32=x by omega,
      Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      show 1+x=y by omega,b,east_mask i (by omega),u]
    simp
  · left;left;right
    have z : index (x,y)=x+16 := by simp only [index];split <;> (try split) <;> (try split) <;> omega
    rw [z,Nat.testBit_shiftLeft,show x+16-16=x by omega,
      Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft,
      show x-1=y by omega,b,west_mask i (by omega),u]
    simp [show x≥1 by omega]
  · right
    have z : index (x,y)=x+48 := by simp only [index];split <;> (try split) <;> (try split) <;> omega
    rw [z,Nat.testBit_shiftLeft,show x+48-48=x by omega,
      Nat.testBit_and,Nat.testBit_shiftRight,show 4+x=y by omega,b,u]
    simp
  · left;left;left
    have z : index (x,y)=x := by simp [index,p]
    rw [z,Nat.testBit_and,Nat.testBit_shiftLeft,show x-4=y by omega,b,u]
    simp [show x≥4 by omega]
end FourByFour.Fence
end FileMaskCover

/- NormalMask.lean -/
section FileNormalMask
/- Normal half paths: an edge may not move left across a string of
   independent slides to cancel a backtrack or improve lexicographic order. -/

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
end FileNormalMask

/- TileFields.lean -/
section FileTileFields
/- Four bits per occupied site. For equal physical endpoints the
   stored numbers agree, even if two different starting tags coincide. -/

namespace FourByFour.Fence
open Schedule
variable {i j n k b h a : Nat}

def bit (b i k : Nat) := b.testBit (4*i+k)

theorem window (b i j n : Nat) (hk : k<4) :
    ((((b >>> (4*i)) &&& 15) <<< (4*j))).testBit (4*n+k) =
      (decide (n=j) && bit b i k) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    show (15:Nat)=2^4-1 by rfl,Nat.testBit_two_pow_sub_one]
  rcases Nat.lt_trichotomy n j with lt|eq|gt
  · rw [decide_eq_false (show ¬4*n+k≥4*j by omega),decide_eq_false (Nat.ne_of_lt lt)]
    rfl
  · subst n
    rw [show 4*j+k-4*j=k by omega,decide_eq_true hk,
        decide_eq_true (show 4*j+k≥4*j by omega)]
    simp [bit]
  · rw [decide_eq_false (show ¬4*n+k-4*j<4 by omega),decide_eq_false (Nat.ne_of_gt gt)]
    simp

theorem update_bit (b i j : Nat) (hk : k<4) :
    bit (goTiles b i) j k = ((bit b j k ^^ (decide (j=src i) && bit b (src i) k)) ||
      (decide (j=dst i) && bit b (src i) k)) := by
  unfold goTiles bit
  rw [Nat.testBit_or,Nat.testBit_xor,window _ _ _ _ hk,window _ _ _ _ hk]
  rfl

structure Encoded (s t : Board) (p : Script) (seed b h : Nat) : Prop where
  holes : ∀ j, j<16 → (h.testBit j=true ↔ j∉t)
  empty : ∀ j, j<16 → j∉t → ∀ k, k<4 → bit b j k=false
  labels : ∀ a∈s, ∀ k, k<4 → bit b (trace a p) k = bit seed a k

def initOK (v : Board) (seed h : Nat) :=
  (List.range 16).all fun j => ((h.testBit j)==v.contains j) &&
    (!(v.contains j) || ((seed >>> (4*j)) &&& 15)==0)

theorem joint_digits {b' : Nat}
    (e : ∀ j, j<16 → ∀ k, k<4 → bit b j k=bit b' j k) :
    b%2^64=b'%2^64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : j<64
  · have r := e (j/4) (by omega) (j%4) (by omega)
    unfold bit at r
    rw [Nat.div_add_mod] at r
    rw [r]
  · rw [decide_eq_false l];rfl

end FourByFour.Fence
end FileTileFields

/- Tickets.lean -/
section FileTickets
/- One-sided checks for a pair of normal paths. All formulas below
   are evaluated by the kernel. The auxiliary directory is only a hint.
   Collisions need no assumption, because both paths see the same
   entry whenever their endpoints agree. -/

namespace FourByFour.Fence
open FourByFour.Schedule

def cutBack (m : Move) : Script → Script
  | [] => []
  | a::r => if a=opposite m then r else a::cutBack m r

def roll (p : Script) (i : Nat) := p.drop i ++ p.take i

def prune : Script → Script
  | [] => []
  | m::q => if Schedule.back m q then cutBack m q else m::q

def thin (w : Script) (q : List Nat) :=
  q.foldl (fun z i => prune (roll z i)) w

def act (w : Script) (q : List Bool) :=
  q.foldl (fun z i => z.map (remap (isoSite i))) w

def neutral (w : Script) :=
  Spin.pull (w++w++w) [(0,false)] == [(0,false)]

def exposed (m : Move) (u : Script) := back (opposite m) u

def loopAt (p q : Script) := p.reverse ++ q.map Prod.swap

inductive Reason where
  | ray (i j : Nat)
  | short (cuts : List Nat)
  | model (cuts : List Nat) (op : List Bool) (rev : Bool) (n : Nat)

def Reason.test (v : Board) (models : List Script) (p q : Script) : Reason → Bool
  | .ray i j => i<16 && j<16 && i != j && !(v.contains i) && !(v.contains j) &&
      turns i j (loopAt p q) != 0
  | .short cuts => (thin (loopAt p q) cuts).length<8
  | .model cuts op rev n =>
    let u := thin (loopAt p q) cuts
    models.contains (act (roll (if rev then undo u else u) n) op)

abbrev Bucket := List (Script × List Reason)

def oneRow (v : Board) (models : List Script) (p : Script) : Bucket → List Reason → Bool
  | [],[] => true
  | (q,_)::b,z::zs => z.test v models p q && oneRow v models p b zs
  | _,_ => false

def cert (v : Board) (models : List Script) : Bucket → Bool
  | [] => true
  | (p,h)::b => oneRow v models p b h && cert v models b

def hasWord (p : Script) (b : Bucket) := b.any fun row => row.1==p

/-- A compressed table supplying a hint for an endpoint.
    Low codes suggest a cancellable slide. Larger codes point to
    individually checked lists of possible reversed paths. -/
structure Sheet where
  slots : Nat
  a : Nat
  b : Nat
  c : Nat
  one : Nat
  two : Nat
  three : Nat
  exceptions : List Bucket

def Sheet.pick (t : Sheet) (x : Nat) : Nat :=
  let slot := fun k => 9*((x*k%18446744073709551629)%t.slots)
  ((t.one >>> slot t.a) ^^^ (t.two >>> slot t.b) ^^^ (t.three >>> slot t.c)) &&& 511

def Sheet.inspect (t : Sheet) (x : Nat) (p : Script) : Bool :=
  let z := t.pick (x%2^64)
  if z<64 then exposed (step z) p
  else hasWord p (t.exceptions[z-64]?.getD [])

def gate (limit : Nat) (pages : List Sheet) (k x : Nat) (p : Script) : Bool :=
  if 5+k≤limit then
    match pages[k]? with
    | some t => t.inspect x p
    | none => false
  else true

/-- A convenient literal notation for a reversed path. A byte
    contains the source in its upper nibble and the target below. -/
def unpack : Nat → Nat → Script
  | 0,_ => []
  | k+1,x => (x/16%16,x%16)::unpack k (x/256)

end FourByFour.Fence
end FileTickets

/- Blocks.lean -/
section FileBlocks
/- Split large finite tests at an initial prefix. A failed fan-out
   check leaves the node intact and obliges the caller to check it. -/
namespace FourByFour.Fence
open Schedule

structure Node where
  left : Nat
  b : Nat
  h : Nat
  d : Nat
  path : Script
  deriving DecidableEq

def Node.children (x : Node) := shifts x.h &&& x.d

def Node.stepTo (x : Node) (i : Nat) : Node :=
  ⟨x.left-1,goTiles x.b i,goHoles x.h i,enable x.d i,step i::x.path⟩

def indices : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n =>
    if n=0 then [] else
    let i := n.log2
    i :: indices k (n ^^^ (1 <<< i))

def openNodes (limit : Nat) : Nat → Node → List Node
  | 0,x => [x]
  | k+1,x =>
    if x.left=0 ∨ x.left+5≤limit then [x] else
    if traverse (fun _ => true) 12 x.children then
      (indices 12 x.children).flatMap fun i => openNodes limit k (x.stepTo i)
    else [x]

def passes (limit : Nat) (d : List Sheet) (x : Node) :=
  search (gate limit d) x.left x.b x.h x.d x.path

theorem traverse_all {h k : Nat} {f : Nat → Bool}
    (t : traverse (fun _ => true) k h=true)
    (a : ∀ i∈indices k h, f i=true) : traverse f k h=true := by
  induction k generalizing h with
  | zero => exact t
  | succ k ih =>
    by_cases e : h=0
    · simp [traverse,e]
    rw [traverse,ite_eq_right e,Bool.and_eq_true] at t ⊢
    rw [indices,ite_eq_right e] at a
    exact ⟨a _ (List.mem_cons_self ..),ih t.2 (fun i u => a _ (List.mem_cons_of_mem _ u))⟩

theorem join_front {limit k : Nat} {d : List Sheet} {x : Node}
    (a : (openNodes limit k x).all (passes limit d)=true) : passes limit d x=true := by
  induction k generalizing x with
  | zero => exact List.all_eq_true.mp a _ (List.mem_cons_self ..)
  | succ k ih =>
    rw [openNodes] at a
    split at a
    · exact List.all_eq_true.mp a _ (List.mem_cons_self ..)
    rename_i hi
    split at a
    · rename_i full
      obtain ⟨l,b,h,g,w⟩ := x
      cases l with
      | zero => exact (hi (.inl rfl)).elim
      | succ l =>
        have r : ¬ 5+(l+1)≤limit := fun e => hi (.inr ((Nat.add_comm 5 (l+1)) ▸ e))
        change search _ (l+1) b h g w=true
        rw [search,gate,ite_eq_right r,Bool.true_and]
        apply traverse_all full
        intro i e
        apply ih (x:=(Node.mk (l+1) b h g w).stepTo i)
        exact List.all_eq_true.mpr (fun z u =>
          List.all_eq_true.mp a _ (List.mem_flatMap.mpr ⟨i,e,u⟩))
    · exact List.all_eq_true.mp a _ (List.mem_cons_self ..)

theorem all_true {α : Type} {x : α} {xs : List α} {f : α → Bool}
    (a : f x=true) (b : xs.all f=true) : (x::xs).all f=true :=
  Bool.and_eq_true_iff.mpr ⟨a,b⟩

#print axioms join_front
end FourByFour.Fence
end FileBlocks

/- Samples.lean -/
section FileSamples
/- The residual comparison loops after shortening and taking
   square-board symmetries. The scalar test is checked on each. -/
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
end FileSamples

/- Summit0.lean -/
section FileSummit0
/- Vacancy triple [0,1,2]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R0
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,1,2]
def seed : Nat := 0xfedcba9876543000
def holes : Nat := 0x7
def depth : Nat := 5

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨300,10832472694236651415,10971365152138741024,15105432769630481779,
  0x8c443a00000462d168401200000d03e09078c07e31090b44a21078001405108c83a380000040001a0207c23000d868000003c0e20060200030000901c08070f0680000020343f068005800078dc14000b850242f028006a2e0783016390601c100000000383c000b400000f0202221048483a37000007c003a0001414130000000100003c210085872070582026380d8906035000446c29000c42e00000004a3d138000e000106c3a230800016070006c2c390c8006c24018842e000004c12001d00058240d000620f078ac3e300381c3e001c04c00000e880002b0000c3e3a13830363c1e8002c0a178006c1b198cc1200000e81a15018002a04048042218000c41c0a190003e2c000005c071500048041b8004c00000cc22120c0700000080e400241087400000007c203c1e8a02c260a81000110b000001e10858003a04844623a150002e001d00000040d0945e32,
  0x198b800001405800290000c003a000005c00088206023190c42e00088d4502f1c030100a1f8e42e3a1c0f4622e00000341000054262c170e03201160247e1a000381604118a000000004c6826000cc00150002c5a1503000000d0500040001e000620b1d8c800000001856260000000000e8643800128c00000168e4000f0a0004a34000006e00000006000068001828130282e371c0100800178bc1e1f020942a1e0b0006615048700016198783621150847c03028a40000000003a00000d4421e1e8c4402f0006c06001c83c00370000000160008c0000040ec0e0b0d860001a110106c360d8106611030001445000e0022a000b45a190600c002d1b054720a1f000003c000003437138004636000001a00060981c360000062000980000191b8b0300000000000502824003e198f0000012830100a1380030001306c7c2b0102c402d0e06c283a1e09048000001c0000,
  0x160c4361b050000e00130101e18070f8003b0007800001a8783e130b0541c000083c2c3d160dc001a000000600178007e380d87820241a8447c34198406c241e8b000171a0007e0a000d80006068540e0b0b0f83210000a420000e0000000000e8000b108b400070a81874001b8004a00000d80012128640031000c000000986400000000000051407000000004412000c8342c131d0180a0d118004400000c04600168a40c100000010000006c0029168200035188483200000b44613000c422001f0840000000007c00000006442000981429000882800180c43615000000a00020e02628160586a0b0702c3a1c0000066020000028001c83c000a0f8206c00028c06c000006c000000018460b1887004000500002050d0786200000fc5210000345200000001e270006c3e00158681000048b000000b8001c000e0a0003c000006a00060e07a070a818002b020340218,
  [
    [(unpack 5 0x5112655110,[.ray 5 6,.ray 5 6]), (unpack 5 0x6221105112,[.short [9,7]]), (unpack 5 0x6221105662,[])],
    [(unpack 5 0x4001125110,[.short [9,7],.ray 4 5]), (unpack 5 0x4001125440,[.ray 4 5]), (unpack 5 0x5110455112,[])]]⟩

def pages := [page0]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by decide +kernel

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R0
end FileSummit0

/- Summit1.lean -/
section FileSummit1
/- Vacancy triple [0,1,3]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R1
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,1,3]
def seed : Nat := 0xfedcba9876540200
def holes : Nat := 0xb
def depth : Nat := 5

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨302,2704099532482429521,3439954172249139784,7757473294194326714,
  0x223c298006a160c0003874170b0000038800f806001d46800001840018138700024079bcf80000000722a1297024300c99c7200230046e250a808144d148002005160e004001b000681a000682a791404858072885c00080013c1600070f46a000401024000002070062e1dc54330602050070b80074001b8242e06380400a390002c002012800362b01944004f009341a0912800321a098246e1b058003a07308009600020002e1a000e00025000000c000a8000a00000907608110005a2d3c0300000070200e3303800004a008f40042128000000001c89000000e00000000003c26058342e000f800003902804886e1b800002a000bc3a00000dc7e0c0085c0033000880e000788c0e1312010063c18820520039890883f000a000180787c00321a0ec040f06800501c1687c46350000036301500000271280c4a2119860340a2a1182e361681c0c3d0298c0000158406017,
  0xb4370a0200e290e8000017000e00000078fc00060003c5e001a1c45e36000484c000000000000007c001503050001e000ac380000070482312800000c0f80c00000487410001405458182907c740019000c8343a0000000168185e1606894143814890b40605000002d0002400260008804003f000540000000003b130001247198e03658168007e000a05c4400190300c330d0384631000442e2f0416c00000006c0400128641800038b41c130b8686400108b020290000000050207c8a28000f4ca0000000003f0003c103205018563d0b800005d0006c00000580000000f0145e30100e4041f070000022001d4001a038e4d83a1483400243f92c107f1d0ac0638299407458000c0000011000884b03060d2141c800600d2e0e410001500c76000c8ec00180002c327f0c800001c0005c4e0d3e8c40c00001680215058001a1d0680012160e000001d148a47a2519084582c,
  0xc0a140e40000168e02a1016000002f1c0ec0000000000039040700000000dc0000158805e001f09c1a54000b06c000d17492551d064721a36044002400000607c1e8d400090c8c004002e00000360607000413b80020290c0f4e4001d1c002210104c000f020500048240f000000a89800030008c0021098002a000a800f023190e0000023000000006884001018068000500000001d2480020023a80046001f884461a021381a001d80852391a0606c0008014745600048001f0a9f0d872069d0340820080180000000f61c000640605001ec30482c8542c00048686e4f000a834000007822000000000000b9a03a351d0dc5e1917000600c000103c0005000002c0000000002d00058000000028291f000ce2800184580008800e4530002c000d0d00040000614c4c000181c00360180000170005800573f8f00027068007e5e2a82000001d84810023181018160c8302a00,
  [
    [(unpack 5 0x2162237662,[.ray 6 7]), (unpack 5 0x2173326773,[])],
    [(unpack 5 0x4001736756,[.short [9,7]]), (unpack 5 0x7367564551,[])],
    [(unpack 5 0x2162237637,[.ray 6 7]), (unpack 5 0x2173326726,[])],
    [(unpack 5 0x2351106221,[.short [8,0]]), (unpack 5 0x2351106551,[])],
    [(unpack 5 0x2351126551,[.ray 5 6]), (unpack 5 0x2362215662,[])],
    [(unpack 5 0x2340546221,[.short [8,0]]), (unpack 5 0x2340546551,[])],
    [(unpack 5 0x2340622132,[.short [4,4]]), (unpack 5 0x4054655145,[])],
    [(unpack 5 0x2340016256,[.short [9,7]]), (unpack 5 0x2362564551,[])],
    [(unpack 5 0x2351126526,[.ray 5 6]), (unpack 5 0x2362215615,[])],
    [(unpack 5 0x2340511201,[.short [8,0]]), (unpack 5 0x2351124551,[])]]⟩

def pages := [page0]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by decide +kernel

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R1
end FileSummit1

/- Summit2.lean -/
section FileSummit2
/- Vacancy triple [0,1,4]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R2
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,1,4]
def seed : Nat := 0xfedcba9876503200
def holes : Nat := 0x13
def depth : Nat := 5

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨271,3934045006149554149,4691002798328787367,15452102481661752088,
  0x146e000800000220c800103c000cc0033180784a00160280c360f0007e000f8002a491097c0000040340000000044a3d16800444c298140c00178846c0e0000072000007c7a000002000161680000661697400051e8f800000480056351304c3407038004e1c0988c640021850041b000f04a25020006e1f070004239078005c34060a426001a88000001188000101f0303419001c43604090487c3327800522f15028580c000781c042380000000f024002f04800e20a0a0b410063d8ec2a56000000008060c878360987c7c11078c41c1d0507c520d28850001b0a000bc0000120123c0302000160118c0019078cc34291308c6a00000ac3823000d44622020005a0c1881c00000a88c3c100d0a87e08060001618280300000000003a001a824900000000003509800004a14984fc19,
  0x7054001f834ce5e01800002700028082800000002706840663420800000012800324e198306e00130243a00000200036000fc001900000001b038007e00000f4a65d1f0000c0c000b81800000809031190685c000017068001b80000000e0580a001f00000130009458041904036280689cbe1d000b426001380000323d1f0002a138a870170e8d84e00001a87a6c00198002c1807800170682000281e0000077000a8e601198b81c00188400000000640018158c40026120b000321e8dc2a1c0e83c705c000809834048000039018580010128002222020987a2500000000004000461a0004414000680032002f800b21b001402c44128001021000600039048782e001f8001416198203a000409440070000000000b0586854000b84c25068c0460f000cc62001b0983600048b86210,
  0x2e000e908005b1f8006a12138ac1207110d800001000078160f83000001f0000600078680213000000034160000408000340061010002c0003060a6000c000780b0003c3c360c85c7a11000d000250d0001a000b8007000108000037140b4da001981000051c1582c010785814003e800662a178b0001f00020003f0e868e8000b800000039854646b05080540e1481000001b80000050000010001982c00381b078162c0307812001685c40170008c6a00068006c12038440a010000032001018000541981c342a118000c0030084000c360004030000507c7f1e800003f208005a000a8001a50000140000000bc2a15191c84a0a1a86c6c2a000982e00000000028060002e0800000002a0b0000056140082c00000dc0025000a808160002c3e1f070e000000782410001d0002000,
  [
    [(unpack 5 0x5184409554,[.short [8,0]]), (unpack 5 0x5184409884,[])],
    [(unpack 5 0x5184459884,[.ray 8 9]), (unpack 5 0x5195548995,[])],
    [(unpack 5 0x5195541540,[.ray 5 9]), (unpack 5 0x5495511045,[])],
    [(unpack 5 0x8440019859,[.short [9,7]]), (unpack 5 0x8498594551,[])],
    [(unpack 5 0x5184459859,[.ray 8 9]), (unpack 5 0x5195548948,[])],
    [(unpack 5 0x5110844551,[.short [4,7],.ray 5 8]), (unpack 5 0x5440844551,[.ray 5 8]), (unpack 5 0x8440015440,[])],
    [(unpack 5 0x5110844504,[.short [4,7],.ray 5 8]), (unpack 5 0x5440844504,[.ray 5 8]), (unpack 5 0x8440015415,[])],
    [(unpack 5 0x2110546221,[.short [7,1]]), (unpack 5 0x2110546551,[])],
    [(unpack 5 0x2154156221,[.ray 2 6]), (unpack 5 0x5465265165,[])],
    [(unpack 5 0x5165541540,[.ray 5 6]), (unpack 5 0x5465511045,[])],
    [(unpack 5 0x2154156256,[.ray 2 6]), (unpack 5 0x5465265112,[])],
    [(unpack 5 0x2110046256,[.short [9,7]]), (unpack 5 0x2162561554,[])],
    [(unpack 5 0x2110045110,[.ray 2 5,.ray 2 5]), (unpack 5 0x2154154054,[.short [4,6]]), (unpack 5 0x5110211554,[])],
    [(unpack 5 0x2110045145,[.ray 2 5,.ray 2 5]), (unpack 5 0x2154154001,[.short [4,6]]), (unpack 5 0x5110211501,[])]]⟩

def pages := [page0]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by decide +kernel

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R2
end FileSummit2

/- Summit3.lean -/
section FileSummit3
/- Vacancy triple [0,1,15]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R3
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,1,15]
def seed : Nat := 0xedcba9876543200
def holes : Nat := 0x8003
def depth : Nat := 7

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨2748,13411543507237818956,14848101677137932899,12134954311334644708,
  0x1d85c042d138080e00000003803260002e231186c4e0000038001f110fc183b100a848371d8e400351607800170f8b87c001b0e828001301000300a00012001d8a00014190e470110000052001b03400000008c0000000d40000000001e0001998d02f0b008303816070241d160000000000004c2312844180d1d88cde21308dc543b048004c00140ec00001c0d00012060641c0016024762e0006000001682432101c8007e05000006e1b000b0763a2f85c001c068747a100000050003b860661e1b800002e000f800090887838231685c56000b800002a0000044000b8b80c001a858567a2a0289e31038e80e0d1b8e05e0c168280057060f000730680c003e000280c1c0e8381c0f0909078243b04c003f138ac00000c0000000000606e002003000000b8e0001b1b8f42633110c00033108006e26000004065148b86200000fc440700000541421000266a10800000200094c42d068000030188005464000a03c000c83400010204c722e0000c000006800000f0a800601b000004a2e0605c504e0c0041a1f118180403000f05600008001e3c1b00000110000000000684064101904c48290481c7a03000903c02000a068001883c62381d8803e000b0e8581910058021b021605a29000e83a0d310b83c290008004291b8086400000fc341c018d82a000500000030005c2c0000048006c1d800000b11030003b0006c2c52108d40c131f0ec002e1c95c00191509c482b0a0b4fe1500040e431000401600008dce80d00000302a3e074663f1b0001019000001038178942a01010b40022000f4003505000522e1a8303200148005e00368940434031e864351f84cba1808888663a000880818000244a28040204c2f1b8b45200000241c160c8dc562831830001c0006c52001f8605400170ec0e131b8d000340b0381e0a0001400001f09c4a001f0007816000580026110b46a09078d01e3b000f40079000000000168000201170902e1e000bc6217198d856000f04c143a050e46a0a118003a07000506c0f070002813080d80e6a00078b02a068d0b4000904c004c1f8b00028030b4260e1a0947425060f076001782852001c0003823000001000048d0ca7b09018d6360f0847822138fc000000050001e0005c6e12000405c34000b000121287c1e06098006800000944e261b89800000006c3820098206c23070e00600028a002000015076001d8d4463f0009430330005400270b0fcda72000805400040ec5c240003c000010800c61e1c0b87276051006c31000000012078403e10000003e7f1d8c8001606850000800000342c0700c0000178106a2300070160114000262f0000000390000ca825000081c10100e0000014800003d1d83c9625160ac02361c83400120e81400303500c000b048e8003a0d8f06a190a038582d0d0005c00128ac76001b8ec26360d0f840053c98c3a1b0e8745000100a83200091bcb22a0680000210308c0000000e40000370004000050ec0010000006639270781207058b0523f120905a002b0d49c27130ec0e000c0006a001c0ac081505004a6201500046091501c000d1f01c1a0010000000a150d8463c12868000e180a870000009c3600150bc7e31000001029000c400111100000320d8400004120006400141e8002a150a44a1c030a4a4760010000001d0ac46001b0c83a0006800a6001d04c0000008001600000a83000080a4460e00000623e10808740f050004668000280026170c07600000bc3a21008045c390f0000800000780000160b84804060dcde0c128580a2f060b018030a88c40390005c881d1987c0027040b00a0c130344430000b064001605c002a151b00027100d08a00000281a391380000001d0002e07000b80c1b149288815120fc647e1c8d074060d09cea0a0002c00390003c0038010000011120740027060b80e0115054e808310a8003f1983c70110681c00331c06c4a0017030060c0008400293d0d4783b000fc00000b8180622110ec3037008786c30090004a2d2e84c6e3b000ec1a0f130000a00178d0664b000002e00000005c28000a06400068b4001b128c848002486c7a01048bc680014800ee391d0c85214150ec5e231d8d8701d000701435000c05e000f8e07607090543840000e4763e1d0cc422706074763e068909613110f8766a24800003a1b8f4000a018146c261e0882c000700800331a85c00580a17c001e048a46e3a07800003e0015c001f0688cf43c0005c7011001d86800128e83c00000686e001b8486a2d088ec2400180d800620702476381c80000080608c5c2800058000d14800002c0d0f82c201c8c00026018000622000b822340803470230000058000e000000e0f17446311697c00040591004221f038002c0c9ec543a000146600000000002178d8002c2704460230b8a47e05090243225180543e2b138000009180a8006a04838160013094740c1a8c00000209286219108045c0f0000000000009c1e2a0603834310000026380509cfc001b0702a091f868443800098642e398004c291e0000039000349004398641c09000a87a3a0009c0c000a800601a0306076041e1746a000609000030d0643c0606000203f000104a0201870440000000243200000042f068fc58220701c0a1d001ac00151386c580a0000056141500052001186c6a0f170003632030202c0000084002a1688804180b0547a0f1700014000f800002c0000000081708444521503416461c0000000190c050001c00800580709800000005450241d194500c089ec2200000c0600c0000448360f0000008148000634040841e000000000001689c1820001600007170e436001d8b4001b0e80000010d0c450001e8d4003400000001b018005e0b160dc2639140006828000d0002e000f80001000205c001a80c5c000000052351c0c00020220005c100a0ec5a3b150e8003c19864b4051b800002c1c0e8165012800602706800563d0103834121d8f40235170ec52001d81000000d800341a0980000000008cd8102c05c00231b80000180d8385c5b1c8000078190b4741d1400070571a0c0006800010664e040005c2b0285c1000158444a00001080009001f01c18000b01a19000e0383c12800142a1902c262e070000202160cc6a3c3100062300d028181a1499c1e3b000d82431001e816003080000280f8ec403b168004e1b1f0140c00010803c2112030001a0e1d048001501c527a00000440f070e818151e838662b0006000001207c703e0007c24210b050545e0d0d0002911010321d00064001a050d41629000840413000a05a24098b0423b140c8000d1300000000016800360006c6e000c8a80021070006e0000068160003800001f000001a000e0c000001180000001f8405a7b1d8f4505b0d0a46035188007c25000c8622f000e074190000c5a071c9b87c00000000e7f1a86c46010006452170005472001b0681e02000343c00000c066201e8000009101cc000d000002a25000000a00000d83000138504200198f8085f2d864003704800480b0f000002e000000627040002c03000543627008d0002300070000d0f000002a000003c3e0302046001988400270d8f8482b0b800ce0000074102a100645e002b8dc02000d0001409128a44a343f00046391001866371f87844320e0005a1e12000001e000980000000086033058e800170b04478070a8085a64038d400001508c1a0d090881c00000480029188581619080001c0c170f83a001f8a8587b0480066001b0000028000442a0d0004c000d0a8c86e381c0a400000f8a84a00128003c010b85c003a0707c32163587c4a7d2a0a87a00000d44000098000822128c03e0009000120c0000000001600416000a8587c000000062380d8302856230705860000006e000000048261d860003a108004a000280000010f04c1a20000d86a001c8b85c00088601600028902c061d80072000f0000c04180006c2a0b83c740017868662e00000001b00068181d100002c120d0dc2a2d0d86c122c000bc2800160900025050005c00168544a350504c1e00001840023010b8660400038460a001d40414000405a2618800007a010000617001585a02050001801000f46e0000000262b0010caa04000007c0d1a0542a2c168007200140006c52078002a3a1f00000001d8006c13140ac00001c00044000e834560000084700c000f8322e000001c21000701c07160005c120a044f821139d400001c05c341c1b8008832148bc00300513c48002c8006c250d064002e1a07400001c9200000038000000088ec002e048003400048b46a3c0e800001b0e87410001d8000400,
  0x1186452360e0341036138a06c6e1c018442e000d80000190000015198f432001c908000f0001c223b0b00000001600c2c7b038000001158e84200128a88c000b8680000060c0002a170000c0e1d9880e190000000271e8b04a030000000331d800042c000c07603048e8002c0f800000000054700a1d04446000006c2c2b310543a3e001fce628388981832000004204100a076000d80004131b80cb00d1b1d4022e0f164004b0600052161c8a400001c00066330e848083a000dc00240584c4600158805a061f88800331c07c38102500c4a35020d8483c0381400081b05c00150a8d07411170547000110a0261e3e08400001a8784034000c4761035060000c0402c0226130cc00091107c4817040b86600000f000220f8a45a3a16000001e1a99c000c000007420180e05e1301848700714818420f130e00039000040000130444e2d008945632000302c6f158003e0c0f02418001a800002006000683e001c01c001b89c7000278983c00000a82431000241631170e8002e19000000e170c43031178cc000000000743008800142e240185618000006e001d88c00030f0b00a37020cc0e0a168300013080705018140006000170b4003914088606c2c8e0340b1883c1e2c0003c002b0b06c56000e80000280300000031b0a4fe351380000000c858183a001dc1200000300a001a8006020000004609018c426000d87444331085c005a1b8e000181a8d43800000003624000305200000d842000600050372880054371a894000700000c635158c4000b000fc0000190f01200000cc6400000000011000004c003e8cc7a000a0140033000005400038005c2f0a8a0360d198180274000905e080707c00000001c4e1b058202e1a1485c160100054001d1d800002e020e84000000d0543207000000c0180010450008c180032084305c00000500000098ae0900000340033000da00178883e32000d4c8001f8a0e2000e86c02063a000e22011000003f0c00000090c8bc000009890722e01000363c0803c3e001a8b83a53000d83600001dc342c00000d20002000505c00050121d028000223148340000000704234091b8000d1b000381b1f07c7e00038a034140700010383b800ca00000dc0453000882c2d170b85a0000000003e05000001a0a8006c040b800240a000a800000003880303e8001e131e0d80039160dc14000200072001a8a41e51030900026138001c100789c0604000480c210f0b82e38160b46e1b128bc662a0e0e83a000398c54001683c0026000a41600030e82a3b2783c00701c1301a391b8b0002200000000008824d0001481c6000000005c000c0c8ec1a3186c0435098000a3217884642a2f0004a16070ac301b001006829018000c020c8e856360000046011213448081700058161307c000e000a0000a0000058002a8984c2d0b89860331b8000000180d05c220003400000d0006632010901600170c440041c87c5e3e170684c3a000481e0713880d6630a0e000001b0e80000228ec760d078b00031169c4723a1c0340a34070e042231b89454123f82c6c0006098002e178a82c12130b0500011040002317000000001858282a04000061f0a8c400000b8a468000000034371e86000000a834001805000540413810f22a0000076741881c2e20108fc180010814001e078cc7800000384200000682200180a44877000e410353d8c4000000000200a1b000141a1a89814171606050141c8004c0b02814001f001cc6a00000d02e1a0183c00160b9ec1c0017084642f130001a6b168005603100fc44381907c60000880000113f8006000000280229068c85c001400060611685400001a8003600240007a531c0a07e2e000a4003f00034441d12800581018000000b00100065b18084661d00044002205000000b3a048000b0003800001d07416001500026000400000171187c521a120945c5800000540c098941802188404c3716058162e160a88e35270002029089f82a00148041e171c8000a22148cc7c28129306800000341c001b0ec202d0283878401d00048001b800be10000740000000b830000004810000a800482a1684456000d800741e1e8804e2f170004a03000a02a2406800140005800023d1e8e000091d0c81031168347c2c1e800542c048c842002700000050800000000006cd4020c000641a0b0380055000847c1f0e80080050a0e42e4c000ac142c0f00c6c13148bc00000007c04000e800002426838000e1c82c1a071a83c000f11094001a170f05809190747e0b1f09c36210005034000000054260e0001a021a8309e1900000560000000582f000fc3622000045a000005856001f0ec34301a8643e2511000380500010640001834000c318507c1a0289c062118800261e008b4007c04800004716158203600010027c0703062231c104000003028b83b190fc00111c05008471d80000391985c00021d93462281b08c2e00330003c3a1080014070002cf6570002c541a0609c0a0000070082b0002c260d0f89c6030170a85c2d000cc2228140940000140f4243f020d01800000407601000a01c001b10c00001b8e85e33100dc5a0016800003b0007c1e2e000d00a18080a04a00008d82809170002c001280c7a3a1f000680d000e040330000000170d8182a54001e00033008a8440016018182d1102042001603c0e001e96c6e340000076001985400202d89470190f80000090a8000000000607e200004c002d0209400100d8d0620005800ac00000945a000688c58060012c7e70000280035098e450391d8f41817158b4000d0308c3000118006c2a1a0ac2c3d1a068360700068ac361a0381075190cc001b000006000170d890000004800003c8b4600b090741826000006e00000b8086e00000461c0e05c520000000ec0016000283a068f06020098002e00001e8001819000582a000f086171f000400003074003b1009800000000004001980006341c8b05c0a140005a0b1d830741c0406860300a91476310d800140e010ac22760003cda26000004e3d0e83c5c00028ec14380a8f032290000000250003c34301e8740063000d8b800028344000000007634000782816100ec5400148007a00000f43c320d0043600000002c2f1190c1e7f1e06004150b9440c3e0007808031e004480f000941e00178cc1200000c404270c824000a068183e001680c4625180146217128743c00000e87608160a0002a000384817190e00000000d84e320d074743b00000f216148943c2d000000000119409e1e18800003f0b87c722e1c000002b1c988003b318ec4e2e000000e0e188c466111303848221a03814261a0382e27080740009000000014028000c15000106e000b9587a00000001e1908000005c361986e140f048002e111dc3821018944008140b80014020000e00178a80e0c0a0001a0001008000033000141f00904681a13800002013800000a0000000001c80044230007c7618000542e431a000280000034743f0a994020000000002e0d0281a7103854720e199b40c00001980a28000000000000fcfa70108cc5a1f1d0a0003206000741a0002c001b1b028082f1e0002c00170a85c3914800900f148000000040100002190f8560f1f96454340c000220b0006c320c178f820000a89418240101c004109800940d000144a26000202422071245c002c81c3a31118c448291a8a0001b158003075159843633138f40010000e82813130b4f0001b80000001f0000000000000009370e8261e1b80c3c14000e402120807c00001a01c960e098906e000d000761b000005406000e8482f0c0e8262118000002100000001d06800003a028001600198009a3b170005424000380c39000005e393881c223000058441d048c816000d8a48400079101c04148002a000985c480013800242a000003625000cc401a0f86c22491106c3a220506c76000083ce027070d85e0010800000b1008c00330b0901639070985400000001601090f4320000090003b0a8743200000081e2517080281c000003c0000000502c128b8003b14100522e0804c003a0b9b000220609c3a2d000b85c15000b4006a000dc2e021d03c0038138ecfc001587434151e01478001782c2810000780000050004805148006e05070885a37000e8002414000201e0001800190000000150302c00001b0b87a0009000442b00000767a0000072340b8942400138105224078d07a18360005a002480050180008846020681062272000000040f82c000000000000600078560300000125e138ec6200150cc024b1406436000f8641209190003a2d138ac2622118002e2c2f84c4a16,
  0x1800001f0a412290c0e46a000581c76000e89032101f00022001b8441a0d000400011000442a00000002c001b06c260000000002c160ec162e0f0dc08233404c640a1b0ac5010038bc1c16000480000148402c361d00000150000000080008c00000f8000000090007839000b400031e800440018800000e188000026028b8420f1680000331300044031e0001e35078ec2663028001c0f198341404120005c250005c003a0188cfe310e88010001904c3e00019cc40000409c0a2f000e854000f0c0701003838200010030542d1a0940e20150887c2c0015000001f89c0003160587e000b17412001f80000001b80040000013000220a9e01400069b05e3500000b200088d07609000006e00118042a6f030000000128140000000006236048ec6c1f1e86800000009078002984c5e0e0f0701412010d400001a0182e15120dc080b0006c4c000d03c00370f0a000031e0dc2800110005400149d03a110a888180003800000213868a00a068001800150dc002906030002c000543e000189400212f1f400000f0b84c1e1800c00001a9505c241688436341c01c00081d870001201800402d1386808000f030440010880003e00000000000000000c000e0746632858560d1104c003b118a0300003044003f070280000100083467171c4363e0b8b00023000a05a002e0a0003a050004e3a1987c6e000002c3e11180e028000601c48570007ce40d1a88c3203001e870000e8006214000004c001a800f20000000580c0000074190d0c8cc3d000781c1b1080000051d80000020c9c000000005c000a001d00c000b988b40000008180e148806600000001a1d000800c3b0f0342c00000e0081c198200020170b87000170b0201c0006c44051f84c22000189c580f000005a200103c0030000001a251c0000e2d000e81c250005c48663c848004622800122b178700038218b4003200000740000000742200000404a028b03404000c0706f000e41000120dc24000d0600000118005c00120000024000004e0000050501f0b0245600108000035160b06c13170a4603e0a8000018000ac1400198004831130b40435000cc72000805caa231d0006600170b4f4360901c161600000002e118c0502a0000000080b8a01800000287a330005c0035000b4002b001b4c239169880a4e0509848060502400710b8000027008000018030000000101f076000119c003d12014520207800766e0001c002a18874b8000203c303809800000004050001e1301c08111509c74001d8b400190d0002000000005200000740021150e86c6d080ec0000001b40027068a86c00000000a0037844c2000d16c6400180404e00000003e0e098007400150fc00300005c483d000004c1e16000740f0a0e800310c80010160500058263880000003c8a000140980c760d1e82834001a84c6e00000000023138345a30138000624000b812001a8e80000139506601150000e16050cc001402094602e1a8ec320b090001209160986e000008804210782008040a0003c061f800661a0d80000000008cec2a0408c5c08000005e19048806c1f07044380e3a88c683716000000c368444e00090fc0800050006a39188580009168ac465e018007c0e000e4464a0000034360200062051603c0636060282e15098701c400003c6e30100240015119942e2c0a00000000403800000b0007e001c0008a00000605240250000028080905a211d8e0563a058000a71170000023178b440283592818001f0006a00128a00e000f8006a0b2706000341b0703c3a000783a1d0800000371e0000032130ec321731048000300000006a1b888001f0006800001287c000117000b21e01838003604000340016028cc3d20088003e108007e1b0700064001a0d024240000000001a0006014000a40400000e0582c000000835000f800000e800002d0200020000d0005200160f80e001d9447e29000b000001e0a46417138006e32068380057000b03e1e018f800000d0005c35168c8741c1180026000a0a47805058b406260e8382a091f81c6e3512000000d000289c00180883436120000c7f178004a290000028001080064130e000440e1001c00001d8b85e00050f07e3a039f4121e0086800040b8280000008346e00010841e18099d432360f8003a29058000000168c4342b078d0ae360282c52001d88ce6030709c50072d0004c0000054342822800002f1d00c4e00000800000108000000000680000000a4002600000200e000b00027000f06e27160c40a000684400001b088000a0a05c4226000a474310c86044201d890000a168441400000dca80a07800000016000003f000b070091b8e41c2800000421c0c0645a2000000560019080481108800664b098280011000a828091a0fc443a138e41860000b476011a8002e2a390bcc62100000000c0009046360000070370a8ec0000148bc00230008c660f1a0000000190f46e181708c102918078181d048c0001a0002c0e38160344c061b8006e4804884000c1e0fc3e3a0f0c86222068f828001599804293d8004a000a89c000013808003b0000000013d0001003058bc3200078f002000c0cc2400130940046000b800020008400020f894001e14000905e0000000011d02c105e0009cd4390e8003400190004e000002c0000108d06a12060087c3a080a412000189866180b8007e1d0008854261186800200084c2619028486436158001c00168c86221060c8ac7a178000000000000002000cc32271895434130b0740037080c06638000d42c00068a81e57000cc4837180dc54001488c001e01000580004040003609000000000000142e201cc001c03810c424000000006148083c16381d816000c8244c1a04800661b110c40031000744a370504c78291b0002a00238b800081d8340003000dc002a0e1e45e341e80032100e0000000098000a54000005c002a064000038890002e00034002d050d0da0c0f0000200000c42c0000000501e0003c00002e070001d0008ce6150b80842003d1e40e00020d42c1c138140047108d4721700058042c03000002b2580000270c000ac000000072170000000001b880e60f001fc0000030606a000e0fc00241a8b4083900000d2190c0c078211d8004a001a8000005170cc261600098000f000a45a3f00080283f001ec4c2900034003d128e81a1805894001916000221c001a800260000c1e3b0d84846000007c6c700005c120a180f4022d3109434000989046001009800320204cd4001c0542a000f0fc0c0d1a9581a1b18800260b0d0740000070004800068c000000d8002a001a8cc0000000007411128001c5018094400e068001e000b8bc0020048a07a0c098003c30080fc2e1e0b11c2600000cc0056130400e5a0007802000387c1e38000e0341b19800543f048bc1200000007623170301828008280000000f03600000a428671b8682a00348a85817358f87a00000186200108004623000c8120000078260f00134000e128e42039079085c18000cc1e001700002091f00056313000000001b8e44c2f098e400001680c00001d000123d0085858271b828003b1b87456001b0ec001c160b86a0714000342b000341837190001200000840000160785a1e020b80000000880023190405800188141c3d1b8006839058f8a41b170bc023e2a8005200000e850000980018000306c5623000004600020300024001ec001e0e8907e000a8585c00000e8000b0e15c1e00180f8000b068001200160000e2e1f06042040b0f0000000000000e00090001f0f02c4c130000056200e97400001d860264a050004a3e000000007000007475000a04e121f0dc3a2300000001c048001035000006400000b4001b000001a00000344c000f040000b3809028000e8f4002e000a8b2000000000371a8780000000002c00000c06e7d0000002010187c4a120988800090880000001a88400001d03056000708c6a06000684c340d8fc2400000883e451c87c0079000a816000185c1c6e0905c0000180b40033068000013100006a00000006e2e000a8123e260006e2c000206c00120006c090500c3c7f000342600001e80a3a008ec000005800622a1985c62000e0507e281d828103f000c08a1e08028481e0f0dc3e040a0b46a000005c00371980c1e0b000fc100b0004046060e05c54000009c7636018d800030000016373607020281f0740036000d8002d0d800c0001f8000a0011074e6181c0505e0d180c4462e2503058000b8fc3400000000200368805c00000e000001e8d81017000e400001e07c000000000000a1807c4464348e8583d1d0180000,
  [
    [(unpack 7 0x2162a6baefaefb,[.ray 11 14]), (unpack 7 0x2162a6bfeaabfe,[])],
    [(unpack 7 0x5165a6baefaefb,[.ray 11 14]), (unpack 7 0x5165a6bfeaabfe,[])],
    [(unpack 7 0x5195a9baefaefb,[.ray 11 14]), (unpack 7 0x5195a9bfeaabfe,[])],
    [(unpack 7 0x5165a69a5965a6,[.ray 6 9]), (unpack 7 0x5195a96a5695a9,[])],
    [(unpack 7 0x405195a96a5615,[.model [13] [] false 5]), (unpack 7 0x405495a96a5645,[])],
    [(unpack 7 0x405165a69a5915,[.model [13] [] true 11]), (unpack 7 0x405465a69a5945,[])],
    [(unpack 7 0x40549589485495,[.ray 5 8]), (unpack 7 0x40849859458498,[])],
    [(unpack 7 0x21406256955465,[.model [13] [] false 7]), (unpack 7 0x40519554152162,[])],
    [(unpack 7 0x40546551458498,[.model [13] [true,false,true,false,true,false,true] true 7]), (unpack 7 0x40849859655195,[])],
    [(unpack 7 0x51458498594584,[.ray 4 8]), (unpack 7 0x51958948549589,[])],
    [(unpack 7 0x40519554155945,[.ray 5 9]), (unpack 7 0x40549551455915,[])],
    [(unpack 7 0x40518445044854,[.ray 4 8]), (unpack 7 0x51458440544804,[])],
    [(unpack 7 0x21327367263273,[.ray 3 6]), (unpack 7 0x21627637236276,[])],
    [(unpack 7 0x21106256450451,[.ray 2 4]), (unpack 7 0x21406256150154,[])],
    [(unpack 7 0x40516554155645,[.ray 5 6]), (unpack 7 0x40546551455615,[])],
    [(unpack 7 0x21105145041051,[.ray 2 4]), (unpack 7 0x21405415014054,[])],
    [(unpack 7 0x216276bfab6ab7,[.ray 7 10]), (unpack 7 0x2162a6bf7b67ba,[])],
    [(unpack 7 0x516576bfab6ab7,[.ray 7 10]), (unpack 7 0x5165a6bf7b67ba,[])],
    [(unpack 7 0xbf7b67a6ba7b67,[.ray 6 7]), (unpack 7 0xbfab6a76b7ab6a,[])],
    [(unpack 7 0x2132bf7b672673,[.ray 3 6]), (unpack 7 0x2162bf7b372376,[])],
    [(unpack 7 0x2110511201bf7b,[.short [12,0,3,5]]), (unpack 7 0x21bf7b67566276,[])],
    [(unpack 7 0x5110211501bf7b,[.short [12,0,3,5]]), (unpack 7 0x51bf7b67266576,[])],
    [(unpack 7 0x21105112bf7b67,[.short [11,1,8,0]]), (unpack 7 0x2110bf7b675662,[])],
    [(unpack 7 0x51102115bf7b67,[.short [11,1,8,0]]), (unpack 7 0x5110bf7b672665,[])],
    [(unpack 7 0x21bf7b67561562,[.ray 2 5]), (unpack 7 0x51bf7b67261265,[])],
    [(unpack 7 0x21405415bf7b67,[.short [11,1,8,0]]), (unpack 7 0x4054bf7b672665,[])],
    [(unpack 7 0x5165bfab9a59a6,[.ray 6 9]), (unpack 7 0x5195bfab6a56a9,[])],
    [(unpack 7 0x4051844504bfab,[.short [4,7,0,7]]), (unpack 7 0x51bfab9a8995a9,[])],
    [(unpack 7 0x2110511201bfab,[.short [12,0,3,5]]), (unpack 7 0x21bfab6a5662a6,[])],
    [(unpack 7 0x5110211501bfab,[.short [12,0,3,5]]), (unpack 7 0x51bfab6a2665a6,[])],
    [(unpack 7 0x21105112bfab6a,[.short [11,1,8,0]]), (unpack 7 0x2110bfab6a5662,[])],
    [(unpack 7 0x51102115bfab6a,[.short [11,1,8,0]]), (unpack 7 0x5110bfab6a2665,[])],
    [(unpack 7 0x21bfab6a561562,[.ray 2 5]), (unpack 7 0x51bfab6a261265,[])],
    [(unpack 7 0x21405415bfab6a,[.short [11,1,8,0]]), (unpack 7 0x4054bfab6a2665,[])],
    [(unpack 7 0x40518445bfab9a,[.short [11,0,0,7]]), (unpack 7 0x4051bfab9a8995,[])],
    [(unpack 7 0x5110bfab9a8948,[.short [13,11,9,7]]), (unpack 7 0xbfab9a89485440,[])],
    [(unpack 7 0x5195a9efde9dea,[.ray 10 13]), (unpack 7 0x5195d9efae9aed,[])],
    [(unpack 7 0xefae9ad9edae9a,[.ray 9 10]), (unpack 7 0xefde9da9eade9d,[])],
    [(unpack 7 0x5165efae9a59a6,[.ray 6 9]), (unpack 7 0x5195efae6a56a9,[])],
    [(unpack 7 0x4051844504efae,[.short [4,7,0,7]]), (unpack 7 0x51efae9a8995a9,[])],
    [(unpack 7 0x2110511201efae,[.short [12,0,3,5]]), (unpack 7 0x21efae6a5662a6,[])],
    [(unpack 7 0x5110211501efae,[.short [12,0,3,5]]), (unpack 7 0x51efae6a2665a6,[])],
    [(unpack 7 0x21105112efae6a,[.short [11,1,8,0]]), (unpack 7 0x2110efae6a5662,[])],
    [(unpack 7 0x51102115efae6a,[.short [11,1,8,0]]), (unpack 7 0x5110efae6a2665,[])],
    [(unpack 7 0x21efae6a561562,[.ray 2 5]), (unpack 7 0x51efae6a261265,[])],
    [(unpack 7 0x21405415efae6a,[.short [11,1,8,0]]), (unpack 7 0x4054efae6a2665,[])],
    [(unpack 7 0x40518445efae9a,[.short [11,0,0,7]]), (unpack 7 0x4051efae9a8995,[])],
    [(unpack 7 0x5110efae9a8948,[.short [13,11,9,7]]), (unpack 7 0xefae9a89485440,[])],
    [(unpack 7 0x4051844504efde,[.short [4,7,0,7]]), (unpack 7 0x51efde9d8995d9,[])],
    [(unpack 7 0x40518445efde9d,[.short [11,0,0,7]]), (unpack 7 0x4051efde9d8995,[])],
    [(unpack 7 0x5110efde9d8948,[.short [13,11,9,7]]), (unpack 7 0xefde9d89485440,[])],
    [(unpack 7 0x5110efdecd8c48,[.short [13,11,9,7]]), (unpack 7 0xefdecd8c485440,[])]]⟩

def page1 : Sheet := ⟨1020,3039327144033566640,500797485417836455,11853205276608481332,
  0x1c8fc003c130b8002900000482b2c010001f000640e001a1b40827030d060351e860243c00000003e398004651099a45a06000943a0011000042d1b0783e660f800563c000185000001b412340c03834370f000000a01000340c0f0a49e151809cd42a1a000001c138002a611d0dc402e0000000040304868240005c222a0c84c00181b048680005000001e050a05600178f056380008808151c8007000150000e21148a800001789824220c088242c06074dc07030f45622000380000180005c00000e03e3707024006c1180400000b098744e3c030480000000000c001c000000e80000052a9b4000033878001b0100000003288c58051182000110002c00291008c58002f180c400060009624000003c0028800765c000982a0a188a800192e05c560d160ac00201d8b40a5416000001d068e85c4d00000001701948242b06800001e000003c1d000147034001600000000e456310e05000221a800c638100001c1400000181405800140029044ec321a86c5200001a46c1811034764b30800a60205800003a0c000462b001e400003584404000006c3600000647c0e0b8d8e67f2d0182601000001045000745c37000ac0006150b82e00369647a000b0a80021088005c72000dc48281c0d82e62070000607318002416000800012018003c2f158107400220240000140d0e83d0005c563b0008878300201800001d80048000003000641f1bc5601148d0200f140007a22000ec541d0f8000e322e808002e00068961a0d8444e0017800580e181289a00038ec2c7e1903000060004c0000048744009178a40042108c038331a0004a00280d000181c090143633800001b081a4001a14150000e0008c68002806428000b800b6213b1c4202b1d01400113a1ec521c060ec002e0183c04290a0dc00350e88400060a00000310187c74000c0e436640c0ec002800014423a07004a200350000a1c268346c3d280d4003a13024400005000001011874002c0e0e4002c138a80079150006c15088500a76000b000441d8e01a460f0c44c00199ec00090a188003b1080000571c9dc282f0e8200000128dc3677000341c181c0006e33000ac00000982c0000240100044001940e2e1a87434003880c3e6a110dc7a00000bc565c1c0001050028005c30000a03870118a8043400068224e1f8cc001c008641e35091ec0e00000dc20000d0000050109a0001612098300027028c0251c8747400000642a071702800231e028521804848043a270007c1e00000fa5b000005c0b17800522a0001450001b8a4001a1b828d6130e83c564f039e44e0e171541037000081e50070b0000039800e61d020041837000200e22080d000000209810061088800092a16c58221b0bc6e10000a0ba00168949e1d0a0f81612178bc0e28001c81c6a0000000210c0a8004c1d8fc2e3000124160000868320d0d86c501e320d83c000e800403f1e96c8826021a400211d0f018370915c02000c0900000360001010000005c173e03c000027800000203870d05f310580000000d40079010c80c4e00000763e1c8b86c3606800003b0001c02001b8745c001f800e21f1b9982000000b8702c1c1681c75,
  0x7c0c001d4381f100389452051bc00170700000002609c00741c00016320d8e8dc00128001400058d400233303c001a000ecb2001700000001705c0010151a8680e0c800503611860500d00000062f001380000158706e00150b854000c0c45000138b400001b8b400301c8b4ca00068d0002d000d000121f8e42e051789400130c80000251b8000a092e8dc00360006c9a0500000005c000a80028240009e000a8005e16000e4002f120001e001c98c223b00000340026800002e0c0003a103e88c4640000d05c001e0007821178240056000e80020158300c021f0004600170002c00000ec0000000684228000004000001188200370c40000170d4000003820403e170005427038001e00310dc002714000643f000f00000148041c000608c300d158803e0e0d8003800170680e2215048362e0c8000036061683420118002600000002c150d000ba15080f0cc3e000e00428000008629000007a203700094220486c542f1c094002f070ec0028088006e363905088001d0acda01081a8721507088860000000a01d1f038000c3d888003a000e000280d0ec442305870240f048943c41000240022000ec36001e0405c30360fc003a140003407000007c681284800280206812070480032350a10c202f0018400341a000fe00000180e242e068041d0880000130008c7a2711800002408000b8721e85c2e21101807c231b09000001f8703800038904c1f1a01c1e291085c74000c00000301487c28401d800000d1a0681e2d0a8002e161885c04000380010090015000111714418001680008320007400041b0000000030c0583a0b8300022000b4002c248000009000002e0000008005813800001f000480016000a820330d0d0e805140008400190b40236000a000001e07ccc000586800042c028e23b108000018000f80e65000140002118b8307e000000c00001dc52231684c3e000007400000c0907e140600010071503800200003400391101c00001481c002e1d000323f188280023238a05c2e068806c3000028581c020c074382c800ba170000c1a2e1b8180e16118007664080000000390d02800118304c00000801836000009a3f030305a00051a83c270003c1c1d0404c0066000583a13070b400001b8c86a090014c5c0d100547c00380000e000f87c74091584014220000000000c85800000007818010b02c10002f0840c651e9cc74140d000003d0d13860001e800325d210303403078382c0009864004e0c02c4435000a80009080fc2e00330380610080546c42000a454201c0c8000d3e074aa20040006e001d8482a2f1e0546000130d8581d0e0982c00158ec2c2a188581e2f000980000110001c310c0000020031c4f22000018160000178441204010463f2d800000100070742105010562d06874226f328fc7a031887464370b800601e0008c96200a8dc00291e98800471b8a0763e06988040c3a0003457118005e360983c3400370b4040000098183b0000000001e0007800001a8002c00950000000088e6002192c6a1a10800662e1c06c1429000009a271c0006a040002000000b0342c32120f44600248d83c4f0000000002a0000061,
  0x1225238785a0005088da5f00000001e0f0406a140011c5e12000b43600000246000068100000000006e00000003c78190007a1c3f82c5a790013c0000190b0663e17060265d118005a001880c0005170bc000d0d8441400000407e2f00000620000000000f098b40a001b830ac021e85800001e164000700000966a0003400003700094000b81c0a3d19800005b3a8c45c35128ec0000059201a46060507811150b4542d1a8c40001148f43c001e00866070180052351c02c1a020d0a8741d00000582b0c1948a2c168886e252d0005010070dc1c0c0016000000f0007a3b1c8000000188000000001b000151f00400221e8004a2b00078683a17800ec2202800003d0784c3c00098580009060783e5b19844761f078ec5a3700000003c190c000402f884ca2f00050d8000b894782c130280008140f0320000000ce1d0c828480000000ce31001c830050018c04340d800c63a001980000298006c3b1c88468230b800366a0000000040000854160c8004e7f000a0000d0007c4407050500828000905a1d060b852013b8986c260c0981800000d40029170480000210a03c2d000f4c023000001e25168002a37140005005348680000028a85853038fc5c291c0480017168006200000b81032090507a31000885a31038c80832000000016000c06e000500072001d80042002b000001d0e0786a000900054002801800371985c0033000d40000000002c001909818331201c00000d0000000020007e2d168d0002a14024001b000582c01029e800140007c00171180000000c038002700068660c000b4c200000c00000068000016000001a1800000002a000645600328004c18070d000003b834b80a170f84e25029b85600058e86e0f00000306d34854e400018c81e6e058b876141282c2e12000bc4a0000000e800000284c02008384a001c1240000101086a19000b4000013800005c078c46026000007200010800024330b0000000030000d048006612120002c12088485a0b178005c2a000f4003b0a8004c00090005c00168ec00761d0c4103a0002c00151f0745c001b02876001a160001d180f8a000170580003090b81e001d8247a08188b41200079b46621000282600220e83a0c188ac001b34864160e001d070323280054060000000272f8304e0000000003d148d4b476188ec000a1b0002236000003a00140008437070c40448000f01a002b0004c2d160a4a20c1d0001800068945a45198c806001809474290002c6c15210d8102608020000000120065e1d8e84e0000040b04919860960e000001a0e15800003b148300c00150b000190c858040018800122a14000002e0d8004a00001fcb800038289000000006c5c0f0b4001a3b8006200010d800370000036061b800003e00000443a0c8a862100000000000000000100a8301800060b8003c1b03016041007878193e148523b0006c2e00030ac62790006c20041387c70280000078000d0f0623e040006e18000000050128841a000d94076002583400610017c0035001d00067018f82c280c8447e3b1401c6c0c180e0001f00000480c00000500f0780000162180068033201846321d0001a00,
  [
    [(unpack 6 0x405184459884,[.ray 8 9]), (unpack 6 0x405195548995,[])],
    [(unpack 6 0x405184459859,[.ray 8 9]), (unpack 6 0x405195548948,[])],
    [(unpack 6 0x211051126551,[.ray 5 6]), (unpack 6 0x211062215662,[])],
    [(unpack 6 0x511021156221,[.ray 2 6]), (unpack 6 0x511065265165,[])],
    [(unpack 6 0x216256152162,[.ray 2 5]), (unpack 6 0x516526125165,[])],
    [(unpack 6 0x214054156221,[.ray 2 6]), (unpack 6 0x405465265165,[])],
    [(unpack 6 0x511021156256,[.ray 2 6]), (unpack 6 0x511065265112,[])],
    [(unpack 6 0x214054156256,[.ray 2 6]), (unpack 6 0x405465265112,[])],
    [(unpack 6 0x211051126526,[.ray 5 6]), (unpack 6 0x211062215615,[])],
    [(unpack 6 0x211051120115,[.ray 2 5]), (unpack 6 0x511021150112,[])],
    [(unpack 6 0xbfabeafebfab,[.ray 10 11]), (unpack 6 0xefaebafbefae,[])],
    [(unpack 6 0x4001bf7b6756,[.short [11,9,7]]), (unpack 6 0xbf7b67564551,[])],
    [(unpack 6 0x4001bfab6a56,[.short [11,9,7]]), (unpack 6 0xbfab6a564551,[])],
    [(unpack 6 0x4001bfab9a59,[.short [11,9,7]]), (unpack 6 0xbfab9a594551,[])],
    [(unpack 6 0x4001efae6a56,[.short [11,9,7]]), (unpack 6 0xefae6a564551,[])],
    [(unpack 6 0x4001efae9a59,[.short [11,9,7]]), (unpack 6 0xefae9a594551,[])],
    [(unpack 6 0x4001efde9d59,[.short [11,9,7]]), (unpack 6 0xefde9d594551,[])]]⟩

def page2 : Sheet := ⟨356,17689630437451846922,9863413125651751933,130974253421658749,
  0xf160000000158001c07170001a0000000003d00034600e100dc000c0b00078310f83c0e001b00000360002c0000090a4002e1a0006c1a1185c160b000e83c000d000040e060804a0d0b8342200000280013020001436170540000000001c14048000200000b8700f000005a2e0000000000b0ec361e07000102a1982874180406c08141b824462b168b85c000d88c5637178fc40230d0bc300013000302417808623a130607417198c85802060140028080e84000170007034130680030150dc7a1d1185400280f82068381f8380006000940833000b424000a000003c0e0a80000000685e3e030840000018101627048006a34000c03a0005870583b138001c130f07c0025190783a0000000681012000003803008000000000001d0005818000c888700005800762d160001e0c000cc0c35028702c0c1f08c0211000e0740007880720b038e000001b0b82227168b03200170002e3106000002f000142618078a8182e178003c24120747411040006c3d0004c00171f0c0083b0b044001313800680b000f82200020006c00,
  0x240000000406010000680000000ec2014150fc7c000a8006826120b83e2e000b40000000001c3100000001b000d4523112854400618000462504800003a06078000d0001064001c0ac080019034720a13000522b110007023170000012000003200000b4422e0007408000107c0000170a00002000a81a2a048387203148005a37000000026010ac640f000ec000b000007a3b018a87c37130e024230980012371f0844a180000000051f8c84c0a000e400380f8ac000e0d8000c00000b40c000e8e4000f000001c0e000281a00040fc260e1100018060f8000628160780a28000001815188540027168dc0207168a022000008c583b000b02c111089c18191680000000000c00180d02c5e1d000e0500d000f8221d09000003c08800002e1d8044a191b8440025088003a130803400000081c00131d8006c171d088601e1d00020001e034000419044181800078000a00054541b070ec24340006434001c8e828170f8005837068005c0e000004c171b8282621110b86e181c08000001f818740b00000000903800001809030400b,
  0x4c00241404c002a000e80018000c400080b83c740e00000503c0e800761e0801c00001b0b80200040180021000605436000006e1b000905400000000013048006a00000d02e201a0006813180003a000c80058001c0d82e03038005400000007c1016884523919800003a000e860000c0a068290f0cc44021100000081e0007800030a00000050540a2a0b0006a2d1206406121c800561b0d0900035000c45039000b42c330001c00151d0140c040009c5606000983e1a0a000002a0004c00001a02c4c2011848021b058003c00050e85a381308000381702046331486c0a29088c40000000100000000f06e1f168d83626000f468350e05c26000409c1601068b8100002800200d0b8e40000018d05c00098040000178d800001980022281b800202a0e0bc1c280802474001701478001d00056291d84c00390000000261706c32070001c7c220e0482625180e000201d8ec00000009c0819078645026000004c0002074003e108b440001d0b4000a0009804001c07c0018040cc7e00000ec0000158083a041d0bc00351a8001600,
  [
    ]⟩

def pages := [page0,page1,page2]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

def beginNode : Node := ⟨depth,seed,holes,allMask,[]⟩
def n0 : Node := ⟨5,0xbedc7a9806543200,0x83,0xf888fcc0f980f080,unpack 2 0xbf7b⟩
def n1 : Node := ⟨5,0xbedca09876543200,0x403,0xfcc0fe00f400fc00,unpack 2 0xbfab⟩
def n2 : Node := ⟨5,0xeadcb09876543200,0x403,0xcc40e600cc008400,unpack 2 0xefae⟩
def n3 : Node := ⟨5,0xed0cba9876543200,0x2003,0xe600f000a000e000,unpack 2 0xefde⟩
def n4 : Node := ⟨5,0xbedc0a9876543020,0x805,0xf880fc00f8007800,unpack 2 0x21bf⟩
def n5 : Node := ⟨5,0xe0dcba9876543020,0x4005,0xcc00e0004000c000,unpack 2 0x21ef⟩
def n6 : Node := ⟨5,0xedcba9876540320,0x8009,0xfffcfffafffcfffc,unpack 2 0x2132⟩
def n7 : Node := ⟨5,0xedcba9876543002,0x8006,0xfffffffeffffffff,unpack 2 0x2110⟩
def n8 : Node := ⟨5,0xedcba9870543620,0x8041,0xffc0ffe6ffccffc4,unpack 2 0x2162⟩
def n9 : Node := ⟨5,0xedcba9876503024,0x8014,0xfff0fff9fff3ffff,unpack 2 0x2140⟩
def n10 : Node := ⟨5,0xbedc0a9876043250,0x821,0xf880fc00f8007800,unpack 2 0x51bf⟩
def n11 : Node := ⟨5,0xe0dcba9876043250,0x4021,0xcc00e0004000c000,unpack 2 0x51ef⟩
def n12 : Node := ⟨5,0xedcba9876403250,0x8011,0xfff3fff8ffd0fff0,unpack 2 0x5145⟩
def n13 : Node := ⟨5,0xedcba9870643250,0x8041,0xffe6ffd0ffe0ffe0,unpack 2 0x5165⟩
def n14 : Node := ⟨5,0xedcba9876043205,0x8022,0xffe3fff2ffe7ffff,unpack 2 0x5110⟩
def n15 : Node := ⟨5,0xedcba0876943250,0x8201,0xfe02ff30fe60fe20,unpack 2 0x5195⟩
def n16 : Node := ⟨5,0xbedc0a9876503204,0x812,0xf880fc00f8007800,unpack 2 0x40bf⟩
def n17 : Node := ⟨5,0xe0dcba9876503204,0x4012,0xcc00e0004000c000,unpack 2 0x40ef⟩
def n18 : Node := ⟨5,0xedcba9876503240,0x8011,0xfff3fffbfff5fffd,unpack 2 0x4001⟩
def n19 : Node := ⟨5,0xedcba9876053204,0x8022,0xfff3ffe8fff0fff0,unpack 2 0x4054⟩
def n20 : Node := ⟨5,0xedcba9076583204,0x8102,0xff01ff98ff30ff10,unpack 2 0x4084⟩
def n21 : Node := ⟨5,0xedcba9876003254,0x8030,0xffe0fff3ffe6ffe2,unpack 2 0x4051⟩

theorem parts : openNodes depth 2 beginNode=[n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21] := by decide +kernel

theorem portion0 : passes depth pages n0=true := by decide +kernel
theorem portion1 : passes depth pages n1=true := by decide +kernel
theorem portion2 : passes depth pages n2=true := by decide +kernel
theorem portion3 : passes depth pages n3=true := by decide +kernel
theorem portion4 : passes depth pages n4=true := by decide +kernel
theorem portion5 : passes depth pages n5=true := by decide +kernel
theorem portion6 : passes depth pages n6=true := by decide +kernel
theorem portion7 : passes depth pages n7=true := by decide +kernel
theorem portion8 : passes depth pages n8=true := by decide +kernel
theorem portion9 : passes depth pages n9=true := by decide +kernel
theorem portion10 : passes depth pages n10=true := by decide +kernel
theorem portion11 : passes depth pages n11=true := by decide +kernel
theorem portion12 : passes depth pages n12=true := by decide +kernel
theorem portion13 : passes depth pages n13=true := by decide +kernel
theorem portion14 : passes depth pages n14=true := by decide +kernel
theorem portion15 : passes depth pages n15=true := by decide +kernel
theorem portion16 : passes depth pages n16=true := by decide +kernel
theorem portion17 : passes depth pages n17=true := by decide +kernel
theorem portion18 : passes depth pages n18=true := by decide +kernel
theorem portion19 : passes depth pages n19=true := by decide +kernel
theorem portion20 : passes depth pages n20=true := by decide +kernel
theorem portion21 : passes depth pages n21=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by
  change passes depth pages beginNode=true
  apply join_front (k:=2)
  rw [parts]
  simp only [List.all_cons,List.all_nil,Bool.and_self,
    portion0,portion1,portion2,portion3,portion4,portion5,portion6,portion7,
    portion8,portion9,portion10,portion11,portion12,portion13,portion14,portion15,
    portion16,portion17,portion18,portion19,portion20,portion21]

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R3
end FileSummit3

/- Summit4.lean -/
section FileSummit4
/- Vacancy triple [0,2,5]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R4
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,2,5]
def seed : Nat := 0xfedcba9876043010
def holes : Nat := 0x25
def depth : Nat := 5

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨501,2444920007784891316,13813117409762246764,4708513904554434478,
  0x1e80000110a0547e290c8b06021128c40a0000040661e128b068001d800000713800161b0a0a892001d0d81600198dc2c1106864323b0007c0e301f08400001f03cc4090007c740f1180000081187400313a0003613130b43832158007e0c030801436308800000100000400128003a0017060720014838000000068860c121fc1c00028546433140000a241b08c00000f010003a000e410030c8e0741905800001e088cc0e0017088003d000f800001409c001d1b990660c1d8000615068005462110007000001880037000305c4e188cc00000009834001b034783100098760000000580f048c850330e054062d05098261031090001a00000322908850641c00004aa000d0ac1400000007c1b1280000050008c00411e08c68200e9041c00000001c200008420011b8cc32003707400121380000060902062061187c0038001a434410e8dc5e230009c7800150007c24088dc34001a0002a160480032001c868002c000942c1000058481304054003705800300b0002c0016018285c03190309c0002800002f0780046301900000161d8641a4510010ba00000002e16148a80e38058a4080c0704c00001c0982a1b0000000000d8001a241304000001d00014090c87c200014800401c040006c270b000121c060b88622090c47e1613800a026020447c3a000b0fa000003c5200038740000000f82604001c400240400000371c86816050002c6a140680000140c00000280c8003030108343400010285000150f48c14000e000091f800002e000d44630,
  0x750c8f4003b038a46625059440000170005c00000a0001a15800e820000202a280000442171c0986a000008442000b80000000004c00281492c0c1f0b0003619000c80215000001610160e4263d0f0f0001e1d8a8cc1b1e0000000070783e0000000002f1f08c002719870001e001e47e000d0340208190981e260c0a8003a1300014001206c12111b0c80c021981000090a8005c3c0903c2022000e812000e82c0000000000015001242e1b2e0001a2c138184a6b100180000000140e570d800463211858581b060000022000987600001347408000005e10000004c3b000783a0207048580901814481c00028380e15800002b0083c36311402822191a81c00001906822630505000630a800000000000320c138c44e00000a03c000c0640026050080000181cc9a0d0000000001483c1802140b87008190006436000a0360e010000031399d4000e0f8bc360001854001a1a01c3a0615808002e0a9a4240000068061017820003c000d8103e000503208108b844150b00c342d0f00000000003042240c00000162089466060006c602c000000017190305818000b4484d17040000014058000009800e821000242a230782000000c0501a0005008460002878001b08000502d00000520c1606054001d81402001c8d03e1e138e43c00120003613128000c360003c4a64000003c19100000000150543600000507c3c028ac6e201a800001e0c000520015098061d0b9b87a00168d062000a8fc00060006c0028000b00c1e0c8c8000000000521b0002c723e,
  0x30000000001e00000141c024002518808621a051306820000007e241a05c4a00000c40017110d000030000c001c000cc00230c8000000000003428000d01e00000a87e050f80074261e83c081a0f8001605000a0e03f12854661a030000016040946e0a1f8001a0f0002408221a00066000600024270097000361b8006600120685a16070940800190901629091701c000500036200009022042201c240007808d800000548414078301000000940033108800020190a01a00020004217030d40a4b00000ce110007846003c83c0022168007c35000b85031000583600000006808078a872000480c481200000541d000dc461a16800607c1e0040000000ac445d000d846030001c463f1a15800000680012281a06c5c120003c32002d8b42e000004c3222110005433000c4722a1801c68001e1344024000207800198203c001b0783a0000000281c07000002700010323b0e800002a130ac3216000004808160086c30288e894331b8003c000a000002b0b03c1e100006478000b0d85c2a188205e00190006a76100a41a0000000741b000f43432000006a00190740011038207e331c80046001f8e03a35000a400001804c48001f1b8220f0005c3a34000ac004d1d830000000000000006090001f230086e000000002251f8c89c0004828001f0b8645a731d0304a14050100009018e836203a8ec34200d0305424028d4245d1714000000b8f04c2a000d40000108c4000000000067c0f0003205150cc28170280018130603066140a820003c000f40037,
  [
    [(unpack 5 0x629556a995,[.ray 9 10]), (unpack 5 0x62a6659aa6,[])],
    [(unpack 5 0x629556a96a,[.ray 9 10]), (unpack 5 0x62a6659a59,[])],
    [(unpack 5 0x4084459884,[.ray 8 9]), (unpack 5 0x4095548995,[])],
    [(unpack 5 0x4084459859,[.ray 8 9]), (unpack 5 0x4095548948,[])],
    [(unpack 5 0x3265267332,[.ray 3 7]), (unpack 5 0x6576376276,[])],
    [(unpack 5 0x3265267367,[.ray 3 7]), (unpack 5 0x6576376223,[])],
    [(unpack 5 0x1540546221,[.short [8,0]]), (unpack 5 0x1540546551,[])],
    [(unpack 5 0x1265511021,[.ray 1 6]), (unpack 5 0x1562211051,[])],
    [(unpack 5 0x1540016256,[.short [8,0]]), (unpack 5 0x1562564551,[])],
    [(unpack 5 0x1240652654,[.short [8,0]]), (unpack 5 0x4065541556,[])],
    [(unpack 5 0x1045046256,[.short [8,0]]), (unpack 5 0x4562561554,[])],
    [(unpack 5 0x1045511201,[.ray 1 4]), (unpack 5 0x1540011251,[])],
    [(unpack 5 0x1062211556,[.model [9] [] true 2]), (unpack 5 0x1065511226,[])],
    [(unpack 5 0x1240011554,[.model [9] [] false 1]), (unpack 5 0x1245511004,[])]]⟩

def pages := [page0]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by decide +kernel

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R4
end FileSummit4

/- Summit5.lean -/
section FileSummit5
/- Vacancy triple [0,2,6]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R5
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,2,6]
def seed : Nat := 0xfedcba9870543010
def holes : Nat := 0x45
def depth : Nat := 5

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨496,10022932429918254141,939741756985708792,3402047601127953364,
  0x8e030000b0206600000b84000008a00600000006439168641e390d07c60000702c46040c800000c040b800140d8303a00040302e29199142a0f0c800420004800ea00068000000000d046300b8cc00171080062000003c70361a0f0522e0884000041300c5e041b02c48081c00000260596c003700008382a098005a281b8384c2f0585c5a0019028000004000120b0580000360680000000c0240036088584800050106e2f000e824090c8b066001283c1e38128581a180c8647c001480414000f1e01206050c86a06001c0000015890303b0d85812190e0900000000483e00198001c1200068423d000785a2f060f00000000d4521e0c0d07038100e400000000060250007868010002478380b8005219000383e3d1982c640b060004c3e0019c0000150002200120001e09000ac442b000302c303d0dc4a000b800160e1906400020d0006e710b08c5200070001c1d0e0d4003f06010683e0e8601c00000f05200130c812002c000003f1602800430304c02331d8147816020000c171f04068060c0000006170f0000f108e03a340588c4a1b00070702d0380000170b8002c1d000a4040e0000000290001c000f000887032000447600028780000070443c000a8f872000c8004200000780008060c02a1914880443f0008802000d8747c2c000e02a3a1a8d05000148f80021030007e2f0c0686636130a00000148386e000003468110f0d00034068646e5d110184c0e100e812001a80c7e00010001200000b4621d1b174002c000001419,
  0x130002039000603e250b824000000044383d1b0e0000c000043a0100000461e0d87c003a0c0ac420000000543e000fc1421000682600000a426000005c18191186c3e3d138004c1b000002e0b0507c58000b80032000000c00270f8200c170603c64000e000000c080003e00000280a2d1088c36001a82c00150002c0028040007c3e1b800000f0d800003e0002812001a8843e061c82c00370000070070e884001a0502c000d128001a000a8f07625058fc00000000000040a0307e2e00030000a000004c062b0881a0700000621e1003c2205000d80022090406000000cc2600000e416130383c0025000cc4806140304400048004a000080000250b0000019150d822000501c5c170003c6a00080ac3c00140342a070b08c22020014c0a0000038703a090a452021989c00050b8b020121903800000e068000a0d8002e01000a0560018000002b1800000000808802011e800121c1d8d4003e0e8f4000a0006c00380500000350c8486a10000cc2807000004a350700c0e0a100a07e19110ac0000000000034000281c1c0a8382a0018004303c050006600168bc1a04140000400000006e00000b0662c0e84c16001405c5a001b8987a1b168ac58223a0fc0017198001802000580c18148000005198880a080001c2c39070d46219070001c241180066000d0cc2e0e0506844000e0004c1f000746424170000e001f0640425108000000150000010000cc60000f038580a100b8582e000000800128fc5a200f800fc3b190cc502a000703000,
  0x88700000000004c0600098000c0301c6037050002232150ec3200000fc3c00000780000000bc74000d8605a00000000e00108000000000cc4c161f0000020038240000000280c27110d000071c0dc00180e800002c000881436000b47c000300000000c8a4000b088a4241c1d0000e131a870422e00000042c060002620000c4520a1b8384c140e8380026048541e0e058543800198501c130e8005a0a1709816080c800262008800780e00090660e0981c0000000000002000282c2b140a8000c0c8000400000e81022098441038138004600120580000010002200000000015040f05e003e064000b120a000000705066060000000000e02c440a1501400240009000001e83018250987400000e0f0660000064421e1f8ec0013038702000118e00a370583800180001800000b844000000000003e130a452000a0400000000ac6e000700c0023070000021180a0c834000002a000500072241102c48051f0002a170a0002c1f028205000090284e00000781a3c110000035150000c0b000a4000700000721b1f8f01400000e442033f1383c110006c000d0002874371e0c86c00118280007030bc002112008ec2d00080260014800001f000e86200000e846061d8903600000d00017170d02e00270000009000100032148005802000e048250087c10000002810221d81c1c000181400000006834140a82c5c000981c743a000e45000130ac64000000000000487c762e148282009188082c030e8f44a1b038583e00080640200128f42c3f,
  [
    [(unpack 5 0x1032217332,[.short [8,0]]), (unpack 5 0x1032217662,[])],
    [(unpack 5 0x1240015440,[.ray 4 5]), (unpack 5 0x1251104551,[])],
    [(unpack 5 0x1226511065,[.short [9,7],.ray 1 5]), (unpack 5 0x1251102115,[.ray 1 5]), (unpack 5 0x5615622110,[])],
    [(unpack 5 0x1051120115,[.ray 1 5]), (unpack 5 0x1226511265,[])],
    [(unpack 5 0x1240015415,[.ray 4 5]), (unpack 5 0x1251104504,[])],
    [(unpack 5 0x1051122665,[.model [9] [] false 1]), (unpack 5 0x1056622115,[])],
    [(unpack 5 0x1056450451,[.ray 1 4]), (unpack 5 0x4056150154,[])]]⟩

def pages := [page0]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by decide +kernel

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R5
end FileSummit5

/- Summit6.lean -/
section FileSummit6
/- Vacancy triple [0,3,12]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R6
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,3,12]
def seed : Nat := 0xfed0ba9876540210
def holes : Nat := 0x1009
def depth : Nat := 8

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨7046,9881464116021611922,1154557962424356129,5035470656547257122,
  0x4230158d44c2d172e81a2300028163d0d000580e00048fa2e1c0381e3c0000066005c00000000db2870374b83c50310d0707200090fc000004a801271008cc7a00020a432370000000001300064040e92c122e0f0ec442e1582cb600048b80000160001a001286400d01600068180284012360d0e81e2e14b3c00351b06412430006c003c000a00c3e0780054000a09c007a0a00068001f2100000008d83e36168d4a0350006c0011000840a0409834620614a986e000e8f86a000000800215c8000807000983c00000900e35110c414001c071bc146c048501e3084c38110008028150f0f0001512034520207000403d1296c000101000005e560803405598c824a118184007114800002c0ab540029000b072001daf85ea10500140040da4c740607800682f002d44e0f1b0000022000b00000038702ce2002c902000702000004b801123713838401613b3006000b9602235000f8003a08ad954110b0000081150002a001b801740e00084722a1a80010001b0d0be0d070c05a25038345622008d014000301c00000e868000e1312000000f048383e11a98001a048dc00e42e8000034068bc560d7b05c020b1f848502a058a4700004b044e261b0003edc0d8480e170c0443c22348d04613010c030341f010740b0589000fb000001e000986800210807c1c000a0d44237003dc36000006000001807436000e0485400198000a28190500008683d400271d8a87c000780000a3000284000090a41200160487c1d1782c70040d034343f1f00024003c25400320a8a89423190c840130607c2e0c03074001606800761e128500000358cc28340202444261c81c623a1a0882607040d000004400000180a000002c098004a9b1f80058050311c7a161d27420c71485518bc0c8082a460007c00000308472000b8100600050a41e07090447c36160a104011a8141c2e1003814260787c002d2109c2a100009c66116c8343a22000d400340402c3200002fc00070d04c00001800114090386448221e80000000400024191081832001b00068131e1501a261a1bc0000810002c28058006ec41800052000b8a06e361f9d16800120f4003f0c80062001585c0018600e0623a628001e001b93000350608c3e0b1c8d458150b8ac28256ab705a1f000a438660c8c800210a8386611051247a0d0b05c00063e4307c3964ab8283b1202c2c3000000002f008341a00100005228148003a01068004804000001a19002e004001f00d4e1916800740f148000004000003c321b801e4054d8247000100c8000d00000360300110001a000003836520f438351207072220308c4400050006c4f1a07c48001c2587200110f07691020206c000000066290c03108300000c0000000000027290e4582b0f0005c237f801040f1400000d600098541800034180a6e868000c0086428004701474f7190007021190cc1e9f000a428ed160a400010484c4e1c18000083a1b8740000000c40000018b87402000004214000f404001b0001a0e0e30c7c1e010546200000507c28098003400148005e190603026391b00150260400072370e800420915028086c000d806030d80000000f05c181e05000685b000b46a00030a00439118ac1e00178cc100c148544622040d8680d0102828000005c480d08860000008000783b0001c70122580000000d0d0000618800001a772740000000582e060b0c81600190001a05000003c0300064183800000243d108717000420a8543504b6c5e550f260281e068002c302a8f0221b003e85c1f1800008001585000130984828240e09c3002000e400380031400af1d89c0c00440000e00158045c00158281c0000058420f1f000743e000740039098005200590a80000058002000140281aa6038800e2b1c8003a00110d8000c11000186a1a0a81e24168f0ae9b13a9800000003030e91500000000a8dc20210b810163e020984c2b000910400110445a1b72800b8041404000000e8016405000f40033140785c067d800281616014f41e0f80c682b1e8f1080a190e0000f1d0500031130dc6800029903c1b00038003f0d800001417060b21a128d41600048d0002e0c80c0000168905a2e498b05a2a8c0302a1e1a8115c390a800000311000dc26000003a06100000085000681a00180cc5c221488c000018034722d0000000000b8d44e000eae800001a8a046000206436000002c040c0e1884eb6000000020000cdf83243a246a001e0ec7431003005809118441825000000037118000000080240000000000827000dcac0508a38f62b4a8d04c331f0fc00000e0a42029000d800b8180b8141b00000101716874720a12a50703c15800601f1d8242237000a05c16118ec1a78000000004000584c001d000786d000a4a4001700000000a8087a001b00c08290f8006200138cc12350fa3c3c355f80000001685c3a2c000a07e000a8f9cc2400058561b00000002f1189c0000018cc4aee078e40001328100000040484e2e710404a07180001c00060000a05000242e000005c4600030b4020e00005b44c028f4000d003840022080345e3b0d8000416000842e020981c5622038016e841e038d0031200032271d8597200280bc0011020e03c041c0f000000e0296a1b160945e320001c60371d80000000d0d8622c000001e2a198787e00000ec32331f8e86e12018005c2b0788c6200178007000198a400800d90c2209118440038160f438026b80800265a06c4c001f08000170d1280017000b448380a0040024198e842000488c522f001b06000000c00018020c45c0d1305834000b8dc120a0a8007a2d0603404190085454000e8d82e0059884001e050903e1c000ac7230140d0000000000143d1189c4e002b000003b12c501e00110f8905800000741e108013c440005cd21107894183f030b41a2e0b000000015000002a101a0760d150e83e33070b8002a1d000780b0000c0000023102a40030bdaa0c000001200190c46e040780000003c8000618108a82e2e1a00000671b8b8002d0e05400320787468281c8282c00068740c7403818741c0002c4c2b0580040111824c0000190b45400780645421168000018038ec2800000002c001b3b8000e0686c000b000a81c001c820283887070000015888205015800782e0d85888000f80000000400000a512aac1e280f88468546d0001a002d80030b20c01016001c82c101b149087600000d400261b0088e010f80000003c8c800001aa300011000181200089c97819148005a091985c1400000715a310487c0e130c9641c910b800140a0e07c0000168c832291f05c6a0d0e0b824141d80000260680018cf1800c321900041c654000002a060000018398c000060b0f0784401000101835288000000180f836001904c0000308987c351000042270005c00001c8945639110380049000a000001f8006e13018d836bc0c870c01200005ec0d00800600f0a1403e5a1d06c34151785000060a9442400000001206000f0180009029741f038e83c0801e68421a030e83a1f158680021000d926046b82c6a000ca3046001e8703236168c4763d0200de20e1b080742619000000b048a8402a178003a0005000341d028cc1c1b000bc0633010e5c00000039d0040024800002788c6c07000940013198003c1f0487c00341f02d98001108c003d0000070fa1006c702f168e40000132bc2a00008ec00001e80000081885c1c500e824000d110c800004f8e400001d8b41800090207e0c000004a26000a000000c02470001c04014241a00c6a091f8905403000a804340000c1634050e838120a88400000a1a414af1c0685e00000d40058000015e3e1f801da20338103a0016000003c100a440001d000487906800003c031651e00000a44a3c000008e0000000241c1d074422b619b8027f0316d3600040900000002bc001d080004c011a00000000105820f5000f0763e000007e00002a0143703870221c0003c2e240006136000509c3a32040201400598d9a61a38054001d05b301a2b018d130001306c0000020283e190e8947c2f0f0dcf4261207458aa0e0143e3e06800000000074001b1c000323a010a06a2b0005c008c1900006340301c6a340100158b51d0bc4018100c07802000002c32510d81e1e1e8005a1d000201e00000ac5e00188a06c25148000000003c05c1c2f870423b0000000071f88022001ebc07a0017844601806024461c000c85813058e456001e8ec12000002c4e00168a80009030000037168b4603b00000001c160f40400000bc00110582c6000000e018007d8bd1e0f001bc007c0d1dc440041008487c0000058110b8b40009028244a270002c42180b89c30002b8002235050683a001a8c96a000a9c4023f13008483e010009a00190947cda1080c28284486c32d10004d76000026c0015002d9d2980b0c400130700414210d2480038000a000103d8004400000680000000005a1e0011c003304808603e1c890721403800000011830480002025ba25000e8163d0700c1c0314800001d790d036000e8fc0c181f0c8161c000d000000000020331e97878121d84000001c8fc5c007e0bc0000150f01e8e3c8e8704d160883e00098b44009180003c220c80000000a90868001886c080c1c024561b000000023050b83e3d0c0187e000000000150789c00000e84400001f2b9bc00148a81c2f1b0005428050004800372806e2619878381011000003b0f0406e0d0016062f01695c260023068760008044383d3e0e800350287400231c8c47a001a1e00003081480e00160001e250009474361c06c000019804000d0f83446031f85c280d1a024000a068b80074000f4681e0f00012000f03068140400030250780c6875030c002000b800002a190004c8d138005a02000fc1ed30004474031b8000000000e04a1d1d8e86a66001742a000006d74291904000001702800280000058000d814000b000021c1d0300000060003426350e82068000003908001519000331b020400c2e0a5800009844463c0a9d4180000054223e0000000281103c00f40000000051b88c9e001487cd80005058282d070840000180c40082680004e3c000300010000d47adf0000c781d1c804001b0007400351a0a81611070dc000c000f8680007800160072840000a13800f83b228043c0500098743d2a2a0522b100fc36320189c7c3c0d00006092187026241c8005426000584a151b8513e3a098d81a2a138000833170780234070b80000140744802708e874001d095ca222a800100000068463d098a0ee201a8f4000015800620d548906a32000387c38308f400d0000140020028000000000ec0025090005e20103a80000048004690048ac5e2c3c87c140d000c010211300000000480046053a8e84826000ac3c1a168b06c351c085ce000006400010f0b87a2a04800620d000980025190006c144e8003a171d000000f030f81222170ac00000002c14140a800500000000340e0005144a8128382c1e000002000140042a1d1d80016901b050000b6b8904a0f07aa43e18000ec740e6284c003a1c81c121d000000000000f840000381468311c0b43a08028e4280019860140a020585a2f108a44c0c0025c3426000003e0e002a500050001406261685180125585cc400058e198000e048000012001da001800056301609400160e0a40400000900007000980a0e00034582738800541014000002403bbc00311f8440e084d8bc0019138740007000614800068b000000b054440c03894003b028a8620f008006c0b788242e270a8606e001c07c0c190780000020007432000c3d822351e8ec003529800222c000f83200000f0662707800001f0783982550ba5c2e00018d40024060000042750c1b61c113ec52001b0000023070e86e1c1d8c85e0006854000d37800000000090401c120a0003b1706434b51689800360081c1635000481a00168543a00160c01400210fc38210001c000d2b0a87a011b0000606000540016070083e002d8f40000748102608000945c05028a4000e0006c0001100b8063e010c91433090007c000f00030370a800003329800980c18ac00a0f1e0486e301908006fb07000342900090503b0482c3a3900339381f6c8009631000d4002a1d8005ebd00030fa6b01841ac1c0003c560e0006400001b02c0000010140005168bc2e154f2201820000b44802000000e05198000e004a8ac500a000001205520004412000cc58f813050602d148dd26000004836091d80000000908c0007018c03c590904876121c1686e22000301a301c91c1072190a0701d1284c0a0e081685e3a0f818108d158844024060003c0b000a800071787820294500000260007c00051da85cc2b000b0181f1e0e03600430e90c250287c00340006c00cd0600062000c1dc00170c80c003a078001a1b1e0d4381f140ac02057998412ee7c0182e00150783a3e09a7450260f05c2c09673305a1b00054007a18800003a1e824000e078006a002685c1e006a0cc200d070c4000614a4da8380003c00000005c542d000fc0038048b4001f00004789a5f80c56300389c00000f0b87ce4068784c03070004a3d1a0287400180bcf8290505cf8001b0941200148b0502e0008400b90a80000000000112210506400040000050040a2047c2d1200010001a000380000000000f1c0106e3b138604c1a1c0e4d4000e80024001800000121a0000420070a066010f8483e001987cf400000954c201407400000282c6c7f1b0d000001983800011a0902803038487a3b490c4681d000000003000000019000000023000dc5035070d06c001e87400480b001e00000000000012098302b018e44e1e198244c020c82c0009100000c1c3a0003e111d8bc4e000d0005002000d028160185044c3040987834118280c001a870000012100002a160000024000cc000000048303e0001000160c000002e001d03c0b0309800360f0100017168c02cd2010e020af1d0c400040c83072022e0846002088686ca50000020351a0745200048e0000000000000002888000e1e0985a000200000001c0dc7c32238240a2a000fc4e000084de41e178fc00150000008100280040250e0747600000583215000b05ab51786c28d20e2704e23438002a001f8007e160a000000007854740e18040001f0005878004980008044d800642c098000000038006a0b018280a00000b862008e8007c000480068291f80070340f800003903abd1a00000000045370d864291f0a4000d170c462190703c000c00098002e1684400175604c0000088d4840500054002c000c8001a000c400051800024ec0e80000000182416260182c76380e8f06676170341ccb1b03c5a000b07d1e13110f076900d0985e001b0a84a3c038484ead0186848011786c0000178000001000bc681f130bc00371801000c200091e20a0c8005e13138084c2d000586400350005c1c0336400441d8302a201d00c6c89040e0000019a1c002d19800003d058006213000e820000006c001ec486c381e00035a00000089c00000051884d0a0ec30280f089760c6e010700042885a20e198c842fb0e00c282d0781446141d87974001121c00110f0680e3c0f8007200210c816190500022231488400a60000030a517804000012084041a1c0342c6b0c88c005c018ac2c00250002425000646000058440025003fc000a068b5e2130030c5ac40f07c00191c800149b098013e175b074020b038d0a01f28228622f00000000d408f43c2e1780c00250a089447e068d47635128503400510000014003a40c0c7801c003f148019c2a002044022000006a3e000d4001a0b9b4443a5d8f8062919aa44a1b000007c004503c00e2140687828100d072091e8a1721f1600064240007c1ae617865700e010bc243e0f0cc28001c9e8b42a0d000562f000004e001d0d0002a000007e030c8006001000e4580001840001902824501d00804000b0005000340c0004c160b0485c3e00000060011091ee77078c8000a0408068390f8d43e0e0a00006310a8fc5c280f08800191601074000008014800e800320011808442f1e8a068001609ca29c0006c4e3c0006c660c1613544000cbdc3c00038d42a18000600000048540e001d80034001107c221413855ac500d9a4602840a500c103603c1c16004901c09072045c00038010c1a1e87048000780062007902c5009158305003020585600130e4000b178e454121703074120003400220b8b02a1a0009470c90080028121b0002e00000f4001f000843a41048387000010043c2900068721e010500033128e05200048301c000500416001684888000fae8700c010fc5000090cc1c3e1e88c000118080001c108d00000000bc2a001e8006400190506c00178900017158c41a0e000200a39140401c005f0dc982b0487c7c00001d43e1d1408c6e280000030120008c3a0d0c8007694010500034000cc08091c88412231f800662b00000003b1287000020f000102c0589c000a38050180e050e0000000068640d000b4b2090002c042b0c0007e00003dc7a00050c00a210bb80ac1f0f8005828118201e3f00274060e0c8807ee6000980000000793c2c1180800c60500006261b030008b1d0145c2f0f05808000009c6c380000054001d87cde350a01c38165a82974001d8102a250f030743d138ec00951e0a82200058f0362a0f001841f00020140d1d000523a1c9703c5442094006412354121d0a86c02371c0007812000e4021e0f834200b0780068380d8481c300e03c081d000a9640b7f02000ea108046e001d800440700088003b133ec3e000d0987413000c8764116800001f4f85052000032002235633462031e84076000e0c400001c00040001f8647200000b82e0d2c054243e1803c00000013c4200000000014178c400001a02800001c8785628348002e30150f02ad0100946a000005c70001000000090a8c0003a138645e1700000003f000002e260e8ac6e34170a4360008090460a000a00a120005868001f10400001e800001a15054601711001b4241f8010232083fc5012000a06200000747a001d869721f0e87804650000c002c3d000003a0b084281f1a078121e110b008381a8d47c38010203a0318220341c1501000001802400270001800381783c6e1d01800c626000386c3513800700014800280000034000005844262a062807835408004600050001a370021454346581c2401100206ead0c28c082107001be000c00192000002870381e8c818100884466000000cc6161904c000000a906c3c0e800001e060b40616108015022678305e000d000e600000d000081a00072180384c00270c8b86427118e4c60018000480b1c8c4000c140f864000032c76000681000650f1907a341e8d42e000b81d023a440481c00000f852080007408ca450f0001e008240c005a0004a00080f80808030002800128e02e000d000002c0180036931e0856820101342ae81323c1a231b8486e06080585e360c00000006e821de1b54800421e1082d1800000a85a001236dd20000000361f0b00030df07058507500000802a0e0c0001a000141c111a81c00120a124a400128080002070300e290000020290181800000386c6e1d000f022030f060142c1c804581e5f0007a00000005c0f1300000180800030001c0e4042818000280b000b02e0c0b1285cde1b0a8560000070001a37040001606800004c0c00c42130018c2402150007c0d038005a240d8e8002a0c8e86e04000d040000000000090b838001f288644623050e448100d0c45c2c170d8243600000002a0026c000f00174001c4a8e4003b628902e32118004c00000f44c1918800760000055ee0000088002c000042c5a000b0c613000d1f4080d0086c0b1480016001e8887412118680e00148682c0b000004a040201078315d800003d0009c0018190002e0012000540f1a8a0140c150940c2600040001700038002d09800420000048420000000582a000182200008646a34000004e000c0cc263a000800e00000484639000600278418a96a1f002500003001641e180a82c003a1008412100480058003c19c000012828680a11800702f000005437251fc0c3f1905c0c0000001905c15129c63103948fc28150e40000000580a2b0003020360e81c5c0011060001f060083222000a4fa0011850003a0b801ee00000a82e000380036030d8f80200110a85000078291812060dc3e0004820d230000500e00028d800007f8f4c000000000000110004e0e5527c1e0d0004c68321a8003c1d130f41605000ec7e13132303233000286600000003400630a46ca54600076010b840780b00020000f140005a170002dd8290821428000002476940500022000000800fe078580029000c5941917800100b00000160c010000010000cc1c2e1381c323b160007400108607a240d9ac024c0002c1c131c8751e20120481cf600000542a0882078250b81834060d83834180a20c4c0020a94382d0c801102b0e9047a0b150187832000a0007900000000f000101e00500e43a00001dd6a001b8047c340005424383082800000a000000251800540a0406876000f8182c391982400be003381a1f0a06c7224178003000038c03e330d86000221702452000b800244100028122e278442c381d04c500b1c9f4003d0f8482c350009876286b0d000fb1e8c4a848000014c00030982c0d00000061e15838008d04800002f038dc00050605c000f0000000281b8bc3c001500036200d0007a0a1907c00345c8a86000098cc5832153a018300f074000e170443c1200000880a0b1d800000025436be068e45c3a170001e6000034006818854201b1205c4e000a00000870382c4a3812024003d148007a2808a5450000d02800001a00000001c9adae351a0680028000fdda070009468001280000004b8087000000e11a00123b80e120009c7c1f1b040700016000002a1008c001616000582f02be00020088b0201427010001b000cc04140881816000f0285419330881418118d800332d0d40000000000026598043aba0b800320c000e46028000346e2b000385ee01a0005a161c0942a080580050500c82c360c0589c003351080482f0007c0009,
  0x6210709c008a3408c00000014c54050c0280032098817400160606ad448810761e194d00019178c8700016088001a0028dfc58030a80017001c9e20d1d02400000c8c400330018078941e0f83a3d070004c2f0c0ba4c0d1f82c0a1e268b0061d173a400000faac6eb8768b0000003a6c140f000286e1a1b07c34000283468210b00000260d0945600000884a2d0205c620c180114e541c8007a3d050b872000700062000286800001300c62150001800230006c2800000f826090007c2200198a4544b1d8003e000d088008d3d0f012200485c1e001c0007e2e138001a00090000c3f000000013168c8bc00018ac103400098763a000586a221e8301e630304c78000e0b40000110d0001a0000002150004400001c844060000000002b060e85c211b0282600000006e19159b4fa000a05000000381c002d148cc78f31501c4a14030dc363e0b028003d541881a52000643c000002032000eacc1636233f1ce3f000000010560bc0014000000034070a0002a00094003516000622f198045e1d090d464ea1605856110f88c661e0009036150c40c123c1180000311686000000c8906e3115800008f108003600000005230148481221020000033000f43e1f0e8643600098187c2a0084c0010040fc1c250b0690800508044e1e050240003688a40019133c40024158007a3600000000d0a0002c25000c800032fb647a0100000600072000560000001441c0004470321b1c436dc140dc28291e8ac000008000621c18038000a068003600273a81e1a1c06c463e00030001f080a03a3012800002f2c00000220006c00001f0141800110785200028087a18198dc00000000052090c8981a1b6300014211d3b800000c00c32000005052391d010480000054dc0b1b88818000b868623b108b076111680002231d03800314b0380e005587000211d8d4000014a491831590a01417632b8d0000c8e008130d0b4760000024061e11000682f098001400130043a2e118e49710120b00030168892c381d0016a1e001744000000344c00168281e00038015a7f110807a00000343c002e800761e09800721b00000007c048b8300b0005830121689824a01d0cd5219000e5a015018b864200012c1200060940009128d45ce83f0940000028501e3f068c46e300000014181d060000018800003019800561e1b8486e1c1100062001080800000e8b4000018030623a0a0181411168002a0600114002d0009c00290008c7cbc1782c24001b84c263200000001e1389040181289400040606470180b09050180a0004e00120c42e75000a01a112f00c58030b8a030030b0000e00070d4003d0f8001a300a0280019000b40000150dc0000538340024168fc0007000d4403e04001922f0a06800340007800f10002c2600000110600390d40029000001829000c04c13000fc0409060884a190401c0400392b000370a095fc2d00038369a0d8f87a0e010a074371ba3c0041000f02a0007000621b07824fe000f8746c3100029640046834000e000647ee30f9a80000000d85600030a8001416338260100000f6300e0993612000dc0e051b8b800a71c88c721516118008e0a0cc060010890000000089903d00000521d0b044281d0d0683e970584800000b9ac60000d000001a1000c00160000054383e0d036000e000002d13848363b099c0763d0000074b50d0950e08000000000153c8561d180681c2728829820e058d84ad300898649f1a800311b001b800000006c06381c8018a000f00c00124b8847e8d770b82c250008454170d05c00a27905094681c05826362a88000002d04c72340782c00d8070ec00001d914000004800f4000e8c02322000d010341407c36280d280600d1a8c01223000f0cab7118b032ff1f001fe82419d1c23f028000024000dc7c3e16800108300001360a003ac00380107c383b000006a00118287291000540015130000032488b8723818028000d030000034000006802240983c383a0003434000347a310e8c42a1a0009c7a001cab06c0f3b0006a0000024163a000003a3809001042200000743a000cc403b00000000c0007c004f120102c0d0c0a45c1f000002e000004c682f1e8400a0029334000001a5c0031120f03e000e8006a0004810003a00000001e798e0002a080245ce4128d800331a8a800b20603432201e8000020190001a390003cec00019fd20030780000615c8604c00159b86400003c000000b0006200168003c0603248482e120006e1a0006c3e32070a41a001580c663b1294846130001c1208180000000160003e37048985e3a0008068270d8c000000206c12ce002d80a2f00800142154000161d1f8dc3a370d81c0000158805c0b000007056000518cf2000004622010641802052e406330589468001104400041d8e872325180032171980c2aeb0b83c00000d2ac0000198002e0000050541a053a10c1f0009800141a00014001184c6e0008378521f1300c002703058002c0d8104a001198508001d1dc0a000b88c720014894343b598b424000000000000e02c002f1408c1a00000006e32000f800160fbc000fd030586266000dc523312800005a13000003f7700c720016814002f1000202240a0c4181d0000020371605002040f83834158d0a4482600000003c000006c140497c001a1b80c1c311f005c600280340000110e0e2660784c5237000000034000d912000b0681a401080036000cab01622138357a3b028403a0005000009c098dc0023028006e11000c85a001d118443912000203205844203d000204e13478006a270003432791707c463c1b1ccf00000000121d0000000000c8702200170000069120b4100f0f0687615108007c000c07050000002c003515a5c0000000000029190080033070000037000c40200094c4c4030802c00000d08c7a2f1c0000000180004a36000dc2200158a4001c1a000702a120e05a0021800000b043a816160007c64200c0201a1d000fc001a6f3342acf2d8005e00028986e012a0007430090342a00038002a2e030e0661100000421d0d801300000000383e190d0006401000221f0001000380f04c001a0f000047e0800026001a8b0ee0c0007468361d0c038000008046151b000003d02878003c058d400181f8fc0084348644a220a0d400180d80000240e8882c2d0a0001025000fc080d18854761d0004d2400148b83801608618a27000003c001a0680028190bcf0531ca6c0007119406c12198245e00158c800135c050543f000c4300019068001d1180064270580c5a252a00042211189c000c110954a000e0000000098946e3d1b8340c18000007c291d0005436030d06634000dc0032133a47808400d85c350b07000371c89c00321d840003b000551e030f8dc00270025804000484d648a0009038001c830ee5d0f0b00400000cc38720e80000000a0e006005100000001d02c3429058447a1e1a0e418001ea603a3b0003c2a00040d45400002780e190e9e44800650487800010007a2d050000000068ac3800000d87200149703e180004866280a0bc6c250182c38150a0a0005c000b400161e0004c0000000000801800640f0c8380014120253ad31e800001d130007e88150009c0a1d84d74001a85c0000130e42200180b5c6001d8880021000ec0009000782e150c8003216148007030000ac242d01000662e1086c1015000d00000043a828371106c142100000002a268a8002206804701e0f9ec5e00688003c00050903c2609b845400059bc0039000a8001b000005e1c000280006000ac56003286c00000f82c5c240682000001307c5e000000000041d00022b6000a87816128000a00002101838008b028000003c3a04000d45c1e1d800600d68834320e130fc640900000721e00000009406001860400044f82c1b0a57e21000cc002f0c0cd540000234560002844021c10b1c0000170a03868070001223003a81200370007e4f000000a391f8007239000a468000000064003b88000e1000f06a2f1c8bc50a80526d6220198951208170f43a0c0b05c04ea23800662f398000000000591e255c0d8002b0003c000f1e834002f0db78461e00094002d0207850aa0f3d0000d0026000c9090380033000e8622f1a8c836007886c2e0004860120b000c82e0013050002d1e8500236000acf816008505025050b8223a03091d801020780000008740c1f56b104400478c0102a1e9ac5800000505a2f198004a0700000020100364002e158300029188e058bb328dc0000178001a00130a43c310e80018250c19062731d3d436051407400307e0004028060447e20110144a260203074310000000ea1c88dda0c0c8302000000c41a540e0a0489d17800541d188846a007680000130000000ea000f400002b804520019800003d000d468521d8b0586a1e0dc44001983c501d1209c1017000003e1a000e800251c0000000118000000030540002500540012060b86a1a1381cc8000d84c001e1505c00140d0007e3c1c0004e0a1f0d80a0018025c000030001232190002c130002c700016874003a0c0000023168e44e0000000222300084042c1a08c003f05038003b5787870a30007468000b0a40000050a82000000d000001285876024508c7c37000000020000003a1500078b45000058520000064082309800060672a6c001b00000180b1e064220e1f87c3802060b43a18110643008380014237000007000170353a001b0d44e32000e8321a0e0404c4e1c0940023051d43807000a8060a170b000150806c1e001f848000a2580040000b8902e000e38c360012000000e1689800000b9f024061f05c2213050b00000000b8003e0c81860001a8003e080106c00380000018fb038ec00f9168a84817098d47c00248001425008005aa0058794cb8008fc0000000c02614000d5c200000006002108ac58860721400040005c48250026872320009d7e390782c0000000086e30000b852000a00c000d0009c6830000e8aa1500914623f1880000000f800720002084441310800042914800624f000002229130b05c00038445a7f0006016300a83c00230c8c04a0b1a0403639000004800168405208180e43600078005c001b800381f0000072231d8b4003d000c87a00238fc6e2c1f0003a3b0c309b0002c8dc6000000000006018041413598d40a0016890742e148001e00000fc00411830c000f030f0002500068e8000009c00000008c521b168f850200007c000e000007400058004ec9120003c02000004e1b000803236120001225020ac7c270782860250000024bd1c80000ae0109c0079128d86c2a1609800000b0002e000e0c40023388005229001ec00000001032040006400301bb98623b0002c0035060c878000d25c34160f01ce600038005a1500001141c1a83c5c0c0a8641c12260f8001a048ec70e6140ad2c0e000780005140d06800001807e3e1d000101f032c012001b04400a71c02874037680c102b1e8a07a00140c0740b1704c26001700030bb00874066d000d81c5c1295c6e01008a0540900090062700118be000024150811489c361d0004800000003c62000203c661b048c4700c00058001d1d000003d000002e00068f0e6123a09c5c19108d0125213034321c0007800000f000b80a1e1e02a37020001a273586800130003c6028000543878158d000001a15c002807b180021000001218038000c00000c8683700000381c00050000904868542b0a84550000037c08180a8ec46160781c0000000dc403800090345918320003c528c8162e180006234000142c18001c4f02100000e8230e8b0342d0f8000008120144ca5000685a3a1bbf400370d80000cd028e43c000f800340040074002213b146000000c464340e88034b25b8400000000940a000000000000000054040e05836050005c8e3f1e89c3a000f0fc4c000002022381185804000c86834880a04400101bb000000128a00021150cc00170007c00e60b0000020000a47e00000001203140883e000c0dc202d1f0e85631030845c2b1d80062170b800002e068004c37001f07400000007400000000014198004c03000d0600000000081b0d0f40a3e0b00000001183846271d000642e00024c4241c0c84808000c11e0a7b874062c0b0000000730c00e0001808262b0ab58581b1e8a41e1e17870002c002081e0103a0400000b0000000158ec6c321900000001d1b87c171e979ce00032d80008000644a1f198ac5c2000000000047074081e1082858040d024580042800361300008003f0f034360700034326b000f43a3412058261e121a810196c440621a00094003a488885e2b1d8246c050a0b0321a1707818251080030090006d10005bba15c191c8003c2b56801300f000e47698050005e0007801960e1100018de058e40005000000000150001e0004878d03f0680000386d0b400001306c4c00000e400001692c7a0000000001917801a4000005c0c2200001f41d0a80028030d86c001511810000f1d80000351982c36891d80074181680000b43f0003200000001cbd160adaa0015801801e03001e000068000000708380639060d8162e0006c3ac01609400b5060185c0a142a800fe0005c5225000341c00098006a330381c48000b000266416000001f038016c0003040b40f0001c0000070c00000008200a5b110645c3d000243400000f800070702c00250009c00020000000381c001bc0000000120e0004d08000006c48001e068609800320000b000901e1f4287c763c14071f80d0600018043482c6c00000f062d6142e442300680052030007800001e0000018003606e05160000005000d44a1d0008c00004c8005800060180000178dc3863002dc00321389800d41c89478041529c002d1f8000000000001048000001a000301406000f8000000000296a27642f80000060805a3400001140c050dc003e1f00000240e80c22006703c722304028000b000d8e200420000000730a80000000cc402609800aa910004c760c0ebcc00150285840001c0780030168346a352189d24244100000070503800050e9546837028c824c31a8bcb400150005c9906000682f1486000140b000322c030005e1b34038ca0c1a80000340783834c1000987c17088647e024f00000000580000310000000001e03400f9179983c28070004a2b0d0716036180d85e0b510dc6c001b27c000016174001d248c8722917888742d020000025098cc7400180001c00070145400140a4002e002cc000e058844a0d002180401538f47c481d068483b0e0006600000006a1e5680c3e3b178002c251007000070004c1c15188cc64000a800303e112b446000000058631d8007a3d0603c0003188d80000270cc4c02158001a006402cf224128a82e3d0007c00001b810ba161b8a06e0008088363a5b88c403e0000000320007982231201800090007c00370a8184c3f52800002b19884009c0006800b10d0a80054170006e000d800000019020001c0b88400250005442000e85402200b00060064400118230000000db000b04e3607800001f298006a28000007800000010e20038e400170007416130000022220000036130003070be160200a000d03d08d5031946c000e0640000000003c1e000140000178007c0000000001d153d400300983c22000018c005e19000500c0e039dc000006800000013056a400010003c090e818000900026351480010001881800090003cca357408c68001201c001f00034001d1e8ec001a180085a0300409580e07864001c1d8b8fa16110e12e001e8388c000000400001e8fc2800058a0202b098283a3a0481008130f800501b000f84000190c1b0110b098742100068a800158e800a61584000000b800160c060d036311a05c6a0009000520d000d8006718050721567874463f000847015088002a131d0e86c005d0004e6d1109e101a000bc744a000895e16000006400148840a220009c000a000fc42001d0000000030c01ee83e801001e0d0a022321300800230d08400000a8006c00018004e000e8cc00154e0e86c221b000420000000500f0dad0001e048d8520e18800561a360085200198cc70391480058001004068001480028121704466ad1209450ff000dc00000080000280000010250001c4c081c800003307000001d1600000f3000a8601e000006204001207c04130e0002d0205000064e000001b0200000000f80018007080000281a000000b140001a0e0804c0000190cc3e000280024001009cf82014888001900001821314000105e728000000138c400500005c5c000b0003a82120880a0028084023c000e44ac5050d8a0340e07226000c0d030171d8198a041584d4c280f000002500000361e0900050000d8bcf4371106460390001c36260008d3a00000d4502d0008000001a82800230004426541c0455e00000844400418004811068001ee514804003100000242d180d83e00058383a1e0381c00ce0606856000003438b908000102f140006a000004c001c158ec620f0880010211b0004e1a000004e000033c2a003a0000c091e00000343000036700000412001c818641c0980060fb1580036001900050006ab1da4000000062b21b0005e16148346800000ec342d000b000161e16c00000c008142b0e800520c000b80000000b8002800358000b00064660010858000d0400812221a079360907044000d18000f6c10000000b5178f800337e058220d330000824001c400035f87800000016c3e0e0f0002a1f038004a0e00000008d000ec0000148346a3d04800000d1e87060250b000001d1e868001b0007c741a000804c01120006c2f0c83800161d1c44a031c3242e00180380070070018023100d028061b80000600b825f22900068002e0e0d850000382054000a8d86c160e874580f240604c380d0005637018c838220f000703d053bc0000580941c39108082e020680012000005c0000170092000068b400160d08c6e00001d40001000ac001c00089662f00030123200000008800290003b40a0446af148004e1b000d026000c1300094218003a0b1a028002a0002c5c3911cb01603058180c21093a47e0c020b40039138fc110600000480013800240000084006c07800640b1a0e42c1a068ec000012818322616001120000090586d020dc4e0e000a4000d0808432000002c78000015078320a8b452da098440012000006800004d8181c000cc003200088420d0fbf40021790c000121e1a432091f05818004f098001d040000a0d0282c0011060b80039058d5a6001d10904131308848290d8582c21060004e000030000360308c003e0a80000270d0006a001a000681f048ac3600000e074304900000bd1a8006c3f100982c11003f51c0003800ec1a0d800644b0b0a4343a00064001d000c42a3102894003c0000074000000014224c8b43c1c6a85d0e18000006237000c01e0000010342d0980028000c09c4a130007400ce0b80c36231c8086000000203818000084218168100e82000c43e260880000001b8a400380a800002e0e9984804000d44200000d8162d1681400a3060000000270e42604140cc663a0ca606c006684c000b0e878c00c0d82d0c0a000507028000587c001b0000000000e84638000187e001c0fc4c0e0a000000000000323e04800302a0033430360a84c561f1d8d800e10587800175a81c18001d9a45a000f8002ca6088002c2c1b0d41c3200074caf0958004e000508c002d338000e00000540c9e2891c44000a8cc6a3b2e800000012850002400088721710000000f048780001148f01828520b06a5c0d35c2021058e8680000370482c000ac0834000506a0c0011432020007c002c178942000000d0106e0e8242e08000005a91000609c24001b8002b31a101a0f0c019a0340502000084492814260980046000d8d42e0000000006c070687a00078a4002f0007c380015001d43e1000006270601c642e1e00000aa1a0ac4e25180cc54213e9280099000b84c131d06c74000009c003a00010000c0027820070f08cf831000bc1600170001c000782c661307800160d048143a0d1b80016351b0013a20168001a131b8544c0d000d8000e5a8005e31000e5060e000cc003a5e0d47200000b466325301000a30d8000007168001000110601a111a8783200000a132260d00000001b0280afe110cc321b1f80164276a00c600f000cc0002000685a19008d4003d002082c200000002191d8040000000807003098000e000600066195c87850e61f8d400300d8700071058842a0e003d41097000f40c361dbd8000018800120b070000025060e86200000202e00460001c185d87c1a090005c000f07030100000000001c000003a12060841c0a000e0003e000003ad0000440000478ec00391b8000e04558006607000584daf000e836001a0604e330a8745600090bc000023000da281407930001ea3c7c00018bc282a0f8d42a231b0580808040a400341e0380025110b42e000b0904230000dc20211e0005c0b14000001e198241c00000b80200000c800e41f800502c000004e23048b4001d1c000c4001784c221e0001c04c417b201c20113886a001b8281e360000c6c1d000f04400048e4601d0081000320389400821b8483a0004098001c0e0002a007b834b200000c400000f800240003878863f0002030300004c64001493400250e258def2001f44c171a8287c251c8b05804030002816111b04e1f0c05c5000110304000000d99411090fc2e20108005e3d1880064000e8f466320f8b1f6111182c3000000b03a3b000e400121c84c22000007416020007c64360800070001f000623b0e88c28006e82816332c0a46a061d0f466520498c580006889b0b500000302a1e8f86a04000bc0000120a0521c003780034518b41a000380020080f84c001d328283a04038003814108003e2f0009c7e06163e8001f00004360a0000000c20000106000b0380008078314a0017000e23a000bc000e0d8940a000d8187801128e45e1a6904c529c000002e2c75814000d7600032040d0502218178001000000a852005d8002e000e014001c0d86cfcf81587442242688852771c0003a2a4385c202d098684c200d8ec2c000406c0227,
  0x762d049f848221b8018232000d4009217874000061070aa56070c81c0e000ecb007128000800000081600180287a0c050bc0a005c0c46c2e0a8ad7635000d4000000078001b048186a000000000271a8d47200170d05c000b03400000003c5c350da504a00000d478020003c725e0000000cb000081c291a8000800000e00000000b4180e0403400000c0ec1a12000005800000382829198540008000787e000300060121d8545066538fc00733da04560f3a09c3800028682200000e5c60d0000032210c068062a7a0006a1e028846600153280c0e01858222e1b850a40000381489b150f8703a0985c38ad000b4101600170361f0000000240006c0000000b528001e8a11026000806245240980027098d40025148002037140d052ce128004c0000018003000000423e1480016190700000ca008006c02000380017188bc1e2f0d99c00000280000bb1c8002a100c8d472251801026d4188545a040001dc20f15b9c00001300008215180022001289400170002442310025de82816000540b000480000168f0760e000000cdd0e000620e00000001a0f00000001a8980021128b850141aa6c24000f82872b1000705e3a0208460351a800000818800720e1a0ed083450081280001018000017034101c0000000c873000721507000000f0a8347e0600000000f000013a12160601c006280000001c801fc391e1887435000285600070a00000090d47a0d000004c000cb3c0080138005000000004200000004c811181400691f02434001d0586e00000004c0000024360e0b000160e00000703b54819d8001a0001c1d1a3bc2a000109c4ec1070d806000b820042d11064bc0e500000000108d03a00000003af2058a00e0e04bcc3a00018000000150d54a16000018c2b1c000002e1a84c3400010000031090f862a814af00c21398000600000dc3e000f000001400000003b1b0504a30000bc3804129c46c521587c14a600010682b022340001000986a6a000080033000fc00120b83c000b1983c00001080000007f08000000000000000a9b0462b0d0507239000bd7400181a80016040b40024008001c275e8046839038002a00070900015160f42600148880035158b81a0054838901c00020f46e06800222b0f8780000180c8e00005a6072001c80024071b07064001f80000320106470081b924401d100005a000000d3439118006e21000002c054b82c5e1f14a6464001185c080f0480060001284832001d00000000db0522260d0b8500000078581d000006e3702b686c22078006cc8000ac5a000207000301a00400000d0a068280805806007c00c42140005c1a006d0000a00038303e1a1200022001b000203d0c07c4c3307000640000000000e12064040d000002a3c000541e00000f83c27198ac04fe0008862001b8986a280f000443f1c00030030a80068050f8b06e000038c0000038bc66390b03c7a0d0006408000a0000000108c434160c8002e3a1f28c0c5f0d02c001b07818000006b30de190027446ae000040001100ec780016000ae08008d02e252c800ba7f16078000f030642c1b05874ac000085400090007c3404140b800840f0605a3e4c0d0000005b400033060000a000e80002180805c1e0043858542a1c020241b1082c4a080000000171f0007631000b4002c0206c2e33000c8340019800c63808884060008a1c00380509858db00000002c1a06026000007c526154028000043800000f1a800003e128004c100a0000039020d4305a000002e003280000301a800140406089a4a8068d0000000038003f1f9047e3800001f63b00060000d0d0004200001ec000a1100000000c0bc380b170005e240a070000014050623700084360002048181f1f80000000780000277006c0000000a0000d0500c6414290001a0d0a9ec1a0200039b2010f8740031000941c57120a83a000c0ace6001f800641f7e28c64260000000384b86826260505844000000000004f00064005a0340096090b40200000905a0310ab8002e028c0000f148000814050d456002e8c03a37140001c001782c00000a0a86417080502ea60d8983800000045c220782c702a048c07694000004a100000008000730c20e6000d00032050e4300016048701f1600000000d98040261b000025c0e0100018000f8003e748000038000a05e070c82800001b8000000128940016120f052111e0741c001d13400280880008260f8846004188007cb6000dc6e00000007c001285cc615000184e260900000000e82c4a000e06400271983800231c000343b000006600000080e261f8d47a25140c000d91e0002e00000145400000a01c651e8000027000c800000d800180000078001a1abd824c216000008d0a0005e00000040e270c8c800240201438290508c7a6b03940000f0c0a84826163202828003f86e161600020000002c720005800301e000014e001c00c008e00124002d000001e1e100007e000408c00000f9d000111f06800080580042004e0800af31405474ac0c00018041a8a8623a08268746c00044663d000805c010a0f800101c0044e3e0e838562d072249e001004c6a081e8001035008006428000004e39002b052001f8c510001a0a41e2d2800060382f0301000000e4943714800b0771c1300000098144c00000d130010f8006000048b000130013c00000082820311d8007c3a1584c5c00228747e2b0a0f07e0b00048001f0f8543c3f120500c00000002839000e00e0205864542e000f40009080a82e00041902235190b0207c000d45c39000fc00000287c7a001e8b08a001d86c420e1e0004232060745e190c00028251d80000010004cc4000001c5229028000000098cc003b168846a3d0b800341b000002c4d000b04400030740017148a84400028ec4827070004a000003016001e07000360204dec320000c0a32058346e08010dc0044000c5a8001200076b3630c40600630785018138806236060bc4a140000c081f158005200000cc3207000b01a3c000e00ef9110ac160000000440e028842e000f0a4008e0681c802a000d00000030943a000f06800881000000311a1541a0c1b0003400098081aec0d85c0000000cc7429000b42c4d000004c1317000483412188001f000cc44060d0745c3c000586e0d2880036000003c00000380000190b89074191200000041d0681400001fc6c1b000d444070d05c12101b1140000100e0001412b6c003d088a47e000184874710c800c800000c05a000001800031c024183f1401c0a32173c0533c1a0006800070dc463d100000000000d808250009c0000000003a892e0840e2100000263f1fba8002c508f84c3a000000033000580211090d8641a0d0f858c000001da3e088000a381c0a000310f0780400010005200002cc000035af400321c800000b1f03c5803068006200608d07412000ac341c3492c401a1e0003813000800096180f4001f020008e1a000018e000f83020090007876090680006000f0000000718000000038e8001f1b000002e108003c00000004413000e80e290007436251e0002818070006e340f000401703ae4003201820f430000004e1d0f07c000f548000c001f09c42140000074000b8f80000018a81a0a0d02800000480000000c800006f450000017000004c2d120c80037000a0101e170007004078bc003e00070223500001283300000363d00364003a00084680a0008d02000e00c7040001544a000000052c81500032160800000000c8242c1364bfc00351b01000001d800903e0005c2c240487c002e0f02400070001842004500032250f88c54000002c3a412680000091007c3000020002c1900000a03114894ce0014378b23105878000000028223f1889c460000000523d120080000000ec680c0000000100600090011e1c86479000000000148b800371e058003a5e00000091e0e0700e198000013000017a3e1480112114f01000301b00828011e8b84a2e030e9700e0e8243a5912048000e1a8b468000000012001e83034000ea7c1409000b198001487400000000054000031832001305c400014adc0037000dc00130d0a82c2100001921f1c8ec7800000000034068004800100f86c00178005c180008418111aaac0000000007a2f0e8044a00000003e001380008081e0001c010a80c100c038f8641b188b4642a0387978021489400001800402b8000a802180008c500000000003c0f800720263000a4000e8001c210b888462d000000087130003637000a41800028e800b10022426001b05d1a1018864721c0004068950609c7c241c00c4a000a8600012000000a3700000500037000002e0f801c8200000040250b0d40606000c07a2e720a80010018005a210005c00011887c0016000c4000d000b074810f800009838000000000000662d7c8580011532c05c0025038003712040002b1aa4c7e000d83c4a351185c32240000014f50b800002d38000663d1b81026f000000703e1e8000a1902000003000058620000000009b2130000001d000763c5e80070212b8fc562c171900000000b400000d801921705800003a00070201511000140a000fc2a160d8002c1b0000152111d0941c00188ec00240a0004e0219000004f7b2bc6405000f8ba320b8006e3b07000002c770f06808000e5540000018002c1d0006a1e058ec1c00070387400190140000000d848000a0907000100004a99000642433138c96400000c034060880062066c800180009800081f1d8dd040a1c800001b003c02a190a1182e0b190c01400000684a0f0000032001700000d60b800003a0d0481a3a038e068091c850463b0309400d61f81c78001d0c40c000f38848090781c2e00000f8e637000d8703600000643b00010003d020c04491098b000006b8001e100005400080003836001f86830000000024003a0001e3c118208615122c050781c0f40011350004e0a00060001e380a87cf9050a001211885c7e1a130880000100205c201e001f83b1d8000007030c4be000002800001586c8c3118118180e0004c2b97078003a1c050786829000005a00000002e01580e800340d0e9ca00148380023160783a000006c1281078007e00000002c651e0983434123a19008000f000340000000070487c080f1c13c0079003140032000005a0c0f8e83e2400000482200054746f398600000178c0260f0380010000f044000f0027ca204468bc6439150383c9f000d5b0030d0780024000003017070406c391d0f8503f078101009140007e2f00000521b1686034290e80058be0f000003700040040900038742501864404c00000005c1a0dc000d070c8000e041b80419000fd6600000f41234000c010001809000001284860311d064583710800f00a10000000000000640010000001b000d800011b000181b178f41433090000223000012c32168147411018b4003e00054321c17858660900000007d1d82c564d000d4cc001c090d8177c0006000078007a001e80000360000400240000c1a0b04a4db8001d0e46a341a2c400391c010023b1a01808001b80012230a8800019040400000010ac58056107000001c0200e00068d43600008b96e0000050400f0b80000221d06c0084000a05c13000003ea40b090201e0000006000002030000186c201d000707e003f00036001a81000277502400001f8282e210ea8800001680414091c074009e1506400131e05412070000028015d2307c04000106a060a8244a0051000ee004185030000f00000001b851b6120a8ac761c148c47800000003600000741e35000006a04000004622440dce4000f0000018298002a00140740034000007a1b02000466f1b0b05a3d690d400351b0004c2a178280000000005e341b844242b158541a000598c6436118003c2515000340c0980000000009986000b0002c000a0002e4c0b000149515aac00001a0c43c870f000040a1704c7a0000000560009800003007854e80466091f4001b8187400070dc720a06a3018001a0206a00000000000161e0260a090003adf000b05a0f000000825000440c260004c3424000d80a004188c542f050cc0010170b0001e030b400000e800001b030c00000198086e0e0d800162a0905c2c00060dc423900000b6231e08c10352d85808310f0006e3d0bab0421d188005c300282c70d6000f80e1e1a854003406000683c0023038000013c0625390000000000ac6a3810801d04f438640000000242400048007e020f0002426000445a000226c0a2205a3038eb070000024000bc1a22000003622168681618000001a001108014f5198006600000e00e00048b800000784462b2000005a391883800180000026001f0005a5d0d8002c13790140e0f000006a000f0083607188000000098f8202e000003000728000025000384e0c1e054782a5f2580000000900034158fc4010048242c000000000135100000390d06848001503c520b0b00c003a00040480006800543100014000f090b800000007828240c05c780048000543100000000000001c8000c0002c04182dc00510005420001f01c003e038f018002f000f4241a0e8d60b050003a001a05000001900000001f8004419708886a000d8640000068c82e190000058001488000c2000d412003b8002c00150682ec35b0743800058fc00000000000b9000085e0014ad86a0015074002300001722b000881414000d87a12370006e380080000001c06c001d000687a25173c84c241400086310007c54001883c00021c0b800140f001dc19018d400001901400001d801660000060162500078820b1d8003c00158006e200681028001c86476166100000360f8cc480b1a800440b1600016ce000487419000fc50370c0280009000005c001a000760000074701207800702a0d0440047038201c1f148747c3a0e82c6437070347c370005092fc070b4300e0e8006e2b000a072070006462140289406211080000171f800002c00028d42f798005803418a40000088e430340725c4621000e848000a80006000900000281d84c00331f0d0001300000003a0004548160b8c430010a80c00861c89c00390605c6c2c00000103b0f8386c287f87c00155b0003c000e80068320b8a84c2b0823144280600012bd1584034340006c1011000b82e18001cd70000c800780c190c8000d00010362204000641106800682231001b434000681e3e0b838460c26800aa340409060000707000b80d850003b0900000001f80066000205401ab4a0005c1910000000009800762a1400c00f6030004000004e000991a8080a0000018241d0005c1e00760440000320a0000b0e04c003a0007662000f2740000000100000088c05e170900058261108c00330d30c74000001c001d000003228190005e0e090dc00000a07c00005e0a80010100000200000b01a1a00000001d0b0000000050003ce2000a0ce0c58000620c140d83c5e068f00052000ec22c20e8000000051b01a3300000002807000002108848303b1d87400291c8d000140401c0816050006c330000000005a89c4c000007c50330c8005ed31003828030ca2c3400098f000006400048010606c0000090bc3a3a0a8cc0165000002e070e8001e1c1e02400ec000700e083d2142a000d0f448000f8000023018086c000284c00001783800380b000760f000287eb40d8d44400188f8002a000dc4200000184a0039899a400000680000058003200128a0002c158006e001e8dc002f00000580e000a800000f26c1c0004800523b13800700a09010002c000580029000000e080037c4028000002e0b130bc14006c0dc68e50a800141e4e0796e0b00000721d0c06c4a1b0c8dc1608002887a20000780024208303e27728002c0000000341709001283e000bc28001080000031baf45c1e018000006130e8001f000980a2d0300072271a2fc0200188000000100dc22120507866301d8004e37133dc56000005c4c0b1988c4c19000004a2b040281a1c1a08036361a8000000348000e1e1a075ce28130300037508f0123a0201016121480016c1000e0c407080d0ce001888c0000058007e101500072a20781436000718800290a82d8e00002b82e00000005607110787615000e0003f1104c003414920000c001543a000a1a4361a000001e240e8d000260c0980000003ec640e12814a4005588c1a000d80074fb5c0840038000004c2d16a5800301f00840000603846191d800741a00000721c140a036151d0001000110dc0000000007e1e000000000008803e3e000d82c00362241428000f4500000330640019000000a19800520d000289424460041e89060183c01048002c000e0b0be3c0000012b800168702e048006400170105e170183c0c11000c46200002842a12140742c001b03d9429460b8da000001422250500052150b000000c59b60402414814001e00000101e070840000000e06a25170002600138001e6c000940005000504eab1a82426000381040f9120007a03000884800000011a160ea7c7c3d16008000f0f83800471b0007600178004a3a100a9d6320400000091c890003e0b0ec002d768201a2d0500006330008856201826c72002b24c20001d00000000d06c00160a800082d9400808004c0fc4a00130fc623600000002419800083100000381303000003f03aec00671380014000d8000000000a000d5018005adc06808001d00084183f1a1b8007e16800001c000501a1c070a0001004398002c1c061e2120003000190f08c00000600078001e0f05200001a42a0008000280d26084120057850b4000e0000e1d0b800d2191f05c3e00198301c25028004a231e000200f010000000001ac1a27158982c00000001a00190004a39000d830006587804160c0345e000f054000310058361f00000003b3c0183a00158001c041828c000e000001a0000000ea000107d24000c8001e310b0303098002d47c002807cf43f00230000014aec00357a8000011000ec6485070b80000002dc24321f80000001d0381ee2030e4560a0406800310000000051486400cd0e0a442341c0dc0c000300048216980006cc0b0009a0e7f8a40000020140c311800000160a039783e0f8d81e2e11800463e16884522e012d46036000001435000d81c0009800780f0d91006271d0000000090103c00128ec9c00000c0f411100d03413058000c341785c082709050000e0e8002007000000000178007c3a040552a190000000000c0000c000a0bd3016710f000175f800962d6ba6c5ca4128a8b0211da6c9800000b8100a1d36c0027148b40031020e000011e8402e2d000002e3f1b00042204a0cde03f12000000000048000019800043c000000000000b0721c000007c1a460c800600588c005a002d45c0301a50be480106800167c00178007b8080025010002018000019aac000ac46001ebe0100b0004c520000044240a0b0f436e4000300000488988c00128dc380200000001a030a05827002ec1a0f0200000004404836381e0082628000081c001502052a01a8000033000c00e2d1a0000a000a8003200068802a1a000906e0003864781d000001017000006e2a1a8a400350009070e400358222013a9d1204000000037168e4400006050000b0c8d4003b108003a00000004233000000011099fc389f1e32036830009c3a0b140010c00090e8003b00000001f098ac240b3f8a95000000fd6e000695042270f83c6c001d08c16381e0b01600000342c2b000006c33180007e171d000003400000141b000246a3b4f0a85c00040005200158c01421000641a0007800600901a705480158000200170000034060007012000a47827000000000183f0661c0b8e07c000081c3c00078a476051c00c2800000c8342a1c8e0663f059b9fc3a0eb704800178e83069130803816030c8e83623800d0000a0007e390000024ba180006a0e000643a2d770648034078e8c8001d1400000120513ea1070902000130003600031d9c0da0004c1a0001890bca511801f22f00094060b7d82c0026038ec0028178cc54340a800001e0a8bc4c240005c7c2f138193a000907c00004b0000020020e0001f0607000340001444b70e8000008070c4162e0f0a05818000001a0d05074062a000005a0044000102e1c8006ecb4e824c657090001a001b83c6815000505207000c800000000000000c868960103078000002094003646858002a138e44c980386c340c0000066000089468007180000280a928002b1887818470a0f82a265707dbe0000000200e060842c001d000000500098003608801a200140545c0a1d09420381600070000f8000000000740037170e4002b1e8a85800198000035129f85eec1b0dc7a29040746c0000090002c040397e0e1e0c866006597c7e311f8a452d01c000002d00000340000000000f078b800141aabc003a498e8561a1e160002f0f908009c0406000510e8007c001d364000d068f86a1d00a7c640a09800000000000002e39800342d108e40000010907e3f180687e0e000dc0400000e058301280050030000000ec00045c62c000010a285301c0000000443a23000707813100e8120013800060114880001b1a07400116d0945c240100000003f800c6311906c522317890701a0d8007800148ec002d0007c00000d00070000a0607845270b842ee0003c4c1a0003c3e0f0803814000c8d40000098907e0b1282400000c9f1de00148e02c3e7302c141c000e800000a89c52dc000007a000382400001b00070000000065190018c0e000186d103100001c00000000122a0f05c04004a0e840001db7c0c000286c00000d8f04200088fc002d618000e131f8a4323000080023700828583c0b3906c3d00088000009074541f000e4000013088009d000d8001e1d8dc481c3b8e814001aa60000d0000000014cbec2e7e262606e17000a448b70007478001502824063aac800080b001a8140708078141c84c42040025c00ca0600000000000032108b800001f00004002115001fc131b09412002c80d180401898003b19850401b1d8bc701a0302c201d49000022d12b940000130000a30050204a001483400004a0a422131c0a800a70000010041c8c86e00000382c171481482e9108fc4413,
  [
    [(unpack 8 0x73b7abeafebfabea,[.ray 10 14]), (unpack 8 0x73b7fbefaebafbef,[])],
    [(unpack 8 0x73b7abdcedfebfea,[.ray 10 15]), (unpack 8 0x73b7dcedaefbbaef,[])],
    [(unpack 8 0xdcedaebafbefaeba,[.ray 10 11]), (unpack 8 0xdcedfebfabeafebf,[])],
    [(unpack 8 0x8c98a9eade9da9ea,[.ray 10 13]), (unpack 8 0x8c98d9edae9ad9ed,[])],
    [(unpack 8 0x105195a9dc9deaa9,[.ray 10 14]), (unpack 8 0x105195dcedaed9ed,[])],
    [(unpack 8 0x405495a9dc9deaa9,[.ray 10 14]), (unpack 8 0x405495dcedaed9ed,[])],
    [(unpack 8 0x408498a9dc9deaa9,[.ray 10 14]), (unpack 8 0x408498dcedaed9ed,[])],
    [(unpack 8 0x73b7ab9adcedaed9,[.ray 9 14]), (unpack 8 0x73b7abdc9deaa9de,[])],
    [(unpack 8 0x7367a69adcedaed9,[.ray 9 14]), (unpack 8 0x7367a6dc9deaa9de,[])],
    [(unpack 8 0x2362a69adcedaed9,[.ray 9 14]), (unpack 8 0x2362a6dc9deaa9de,[])],
    [(unpack 8 0x105195a9dc9deade,[.ray 10 14]), (unpack 8 0x105195dcedaed99a,[])],
    [(unpack 8 0x405495a9dc9deade,[.ray 10 14]), (unpack 8 0x405495dcedaed99a,[])],
    [(unpack 8 0x408498a9dc9deade,[.ray 10 14]), (unpack 8 0x408498dcedaed99a,[])],
    [(unpack 8 0x7367dcedaeba7ba6,[.ray 6 11]), (unpack 8 0x73b7dcedae6a76ab,[])],
    [(unpack 8 0x1023511201dcedae,[.short [4,9,0,9,7]]), (unpack 8 0x23dcedae6a5662a6,[])],
    [(unpack 8 0x10217332dcedae6a,[.short [13,1,10,0,7]]), (unpack 8 0x1021dcedae6a7662,[])],
    [(unpack 8 0x23dcedae6a763762,[.ray 2 7]), (unpack 8 0x73dcedae6a263267,[])],
    [(unpack 8 0x10235112dcedae6a,[.short [13,0,0,9,7]]), (unpack 8 0x1023dcedae6a5662,[])],
    [(unpack 8 0x407384b7ab9ad998,[.short [14,0,10,0,7]]), (unpack 8 0x407384b7ab9adcc8,[])],
    [(unpack 8 0x40736784a69ad998,[.short [14,0,10,0,7]]), (unpack 8 0x40736784a69adcc8,[])],
    [(unpack 8 0x23406284a69ad998,[.short [14,0,10,0,7]]), (unpack 8 0x23406284a69adcc8,[])],
    [(unpack 8 0x407367568495d998,[.short [14,0,9,1,7]]), (unpack 8 0x407367568495dcc8,[])],
    [(unpack 8 0x234062568495d998,[.short [14,0,9,1,7]]), (unpack 8 0x234062568495dcc8,[])],
    [(unpack 8 0x231240518495d998,[.short [13,1,9,1,7]]), (unpack 8 0x231240518495dcc8,[])],
    [(unpack 8 0x408c9884c889dcc8,[.ray 8 13]), (unpack 8 0x408c9884d998cdd9,[])],
    [(unpack 8 0x10514584988cd998,[.ray 9 13]), (unpack 8 0x10514584dc9dc8dc,[])],
    [(unpack 8 0x10517367a66576dc,[.short [12,0,1,4,3]]), (unpack 8 0x105173dc9da995d9,[])],
    [(unpack 8 0x40547367a66576dc,[.short [12,0,1,4,3]]), (unpack 8 0x405473dc9da995d9,[])],
    [(unpack 8 0x10235162a66526dc,[.short [12,1,0,4,3]]), (unpack 8 0x102351dc9da995d9,[])],
    [(unpack 8 0x23405462a66526dc,[.short [12,1,0,4,3]]), (unpack 8 0x234054dc9da995d9,[])],
    [(unpack 8 0x40736756844504dc,[.short [6,5,2,7,1]]), (unpack 8 0x736756dc9d8995d9,[])],
    [(unpack 8 0x23406256844504dc,[.short [6,5,2,7,1]]), (unpack 8 0x236256dc9d8995d9,[])],
    [(unpack 8 0x23124051844504dc,[.short [6,5,2,7,1]]), (unpack 8 0x231251dc9d8995d9,[])],
    [(unpack 8 0x738cb7ab9ad998cd,[.ray 8 13]), (unpack 8 0x73b7ab9a89dc9dc8,[])],
    [(unpack 8 0x73678ca69ad998cd,[.ray 8 13]), (unpack 8 0x7367a69a89dc9dc8,[])],
    [(unpack 8 0x23628ca69ad998cd,[.ray 8 13]), (unpack 8 0x2362a69a89dc9dc8,[])],
    [(unpack 8 0x7367568c95d998cd,[.ray 8 13]), (unpack 8 0x7367569589dc9dc8,[])],
    [(unpack 8 0x2362568c95d998cd,[.ray 8 13]), (unpack 8 0x2362569589dc9dc8,[])],
    [(unpack 8 0x2312518c95d998cd,[.ray 8 13]), (unpack 8 0x2312519589dc9dc8,[])],
    [(unpack 8 0x408c9884c889dc9d,[.ray 8 13]), (unpack 8 0x408c9884d998cd8c,[])],
    [(unpack 8 0x10514584988cd9cd,[.ray 9 13]), (unpack 8 0x10514584dc9dc889,[])],
    [(unpack 8 0x7367dc9da9ba7ba6,[.ray 6 11]), (unpack 8 0x73b7dc9da96a76ab,[])],
    [(unpack 8 0x10517367a665dc9d,[.short [11,1,1,7,0]]), (unpack 8 0x10517367dc9da995,[])],
    [(unpack 8 0x40547367a665dc9d,[.short [11,1,1,7,0]]), (unpack 8 0x40547367dc9da995,[])],
    [(unpack 8 0x10235162a665dc9d,[.short [11,2,0,7,0]]), (unpack 8 0x10235162dc9da995,[])],
    [(unpack 8 0x23405462a665dc9d,[.short [11,2,0,7,0]]), (unpack 8 0x23405462dc9da995,[])],
    [(unpack 8 0x105165a6dc9d5965,[.ray 6 10]), (unpack 8 0x1051dc9da96a95a9,[])],
    [(unpack 8 0x405465a6dc9d5965,[.ray 6 10]), (unpack 8 0x4054dc9da96a95a9,[])],
    [(unpack 8 0x1023511201dc9da9,[.short [4,9,0,9,7]]), (unpack 8 0x23dc9da96a5662a6,[])],
    [(unpack 8 0x736756dc9da96a95,[.ray 5 10]), (unpack 8 0x7367a6dc9d59659a,[])],
    [(unpack 8 0x236256dc9da96a95,[.ray 5 10]), (unpack 8 0x2362a6dc9d59659a,[])],
    [(unpack 8 0xdc9d5965a69a5965,[.ray 5 6]), (unpack 8 0xdc9da96a5695a96a,[])],
    [(unpack 8 0x105165a6dc9d599a,[.ray 6 10]), (unpack 8 0x1051dc9da96a9556,[])],
    [(unpack 8 0x405465a6dc9d599a,[.ray 6 10]), (unpack 8 0x4054dc9da96a9556,[])],
    [(unpack 8 0x10217332dc9da96a,[.short [13,1,10,0,7]]), (unpack 8 0x1021dc9da96a7662,[])],
    [(unpack 8 0x23dc9da96a763762,[.ray 2 7]), (unpack 8 0x73dc9da96a263267,[])],
    [(unpack 8 0x10235112dc9da96a,[.short [13,0,0,9,7]]), (unpack 8 0x1023dc9da96a5662,[])],
    [(unpack 8 0x407367568445dc9d,[.short [11,2,0,7,1]]), (unpack 8 0x40736756dc9d8995,[])],
    [(unpack 8 0x234062568445dc9d,[.short [11,2,0,7,1]]), (unpack 8 0x23406256dc9d8995,[])],
    [(unpack 8 0x231240518445dc9d,[.short [11,1,1,7,1]]), (unpack 8 0x23124051dc9d8995,[])],
    [(unpack 8 0x10514584dc9d5998,[.ray 4 8]), (unpack 8 0x1051dc9d89489554,[])],
    [(unpack 8 0x231251102132dc9d,[.short [5,1,10,0,5],.short [5,9,3,7,7]]), (unpack 8 0x8c48544084c8dc9d,[.model [] [true,false,true,false,true,false,true] true 12]), (unpack 8 0xdc9d894854408498,[])],
    [(unpack 8 0x10514584dc9d5945,[.ray 4 8]), (unpack 8 0x1051dc9d89489589,[])],
    [(unpack 8 0xdc9d594584985945,[.ray 4 5]), (unpack 8 0xdc9d894854958948,[])],
    [(unpack 8 0x10217332dc9d5965,[.short [13,1,10,0,7]]), (unpack 8 0x1021dc9d59657662,[])],
    [(unpack 8 0x102173dc9d591501,[.short [7,4,2,7,1]]), (unpack 8 0x736726dc9d596576,[])],
    [(unpack 8 0x23dc9d5965763762,[.ray 2 7]), (unpack 8 0x73dc9d5965263267,[])],
    [(unpack 8 0x10217367dc9d5915,[.short [11,2,0,7,1]]), (unpack 8 0x10736726dc9d5965,[])],
    [(unpack 8 0x102162dc9d591521,[.ray 2 6]), (unpack 8 0x10dc9d5965265165,[])],
    [(unpack 8 0x2312dc9d59652651,[.ray 1 6]), (unpack 8 0x2362dc9d59152156,[])],
    [(unpack 8 0x102162dc9d591556,[.ray 2 6]), (unpack 8 0x10dc9d5965265112,[])],
    [(unpack 8 0x105165dc9d591501,[.model [12,13] [] true 8]), (unpack 8 0x405465dc9d594504,[])],
    [(unpack 8 0x2312511021dc9d89,[.short [14,0,3,7,7]]), (unpack 8 0x23dc9d8948544084,[])],
    [(unpack 8 0x23125110dc9d8948,[.short [13,1,10,0,7]]), (unpack 8 0x2312dc9d89485440,[])],
    [(unpack 8 0x1051dc9d89480410,[.ray 1 5]), (unpack 8 0xdc9d894854154054,[])],
    [(unpack 8 0x1051dc9d89480445,[.ray 1 5]), (unpack 8 0xdc9d894854154001,[])],
    [(unpack 8 0x405495a9dc9d5945,[.model [11,3] [false,true] false 6]), (unpack 8 0x408498a9dc9d8948,[])],
    [(unpack 8 0x10216273a667baa6,[.ray 10 11]), (unpack 8 0x10216273b776abb7,[])],
    [(unpack 8 0x10516573a667baa6,[.ray 10 11]), (unpack 8 0x10516573b776abb7,[])],
    [(unpack 8 0x40546573a667baa6,[.ray 10 11]), (unpack 8 0x40546573b776abb7,[])],
    [(unpack 8 0x236276b7ab6a76b7,[.ray 7 10]), (unpack 8 0x2362a6ba7b67a6ba,[])],
    [(unpack 8 0x10216273a667ba7b,[.ray 10 11]), (unpack 8 0x10216273b776ab6a,[])],
    [(unpack 8 0x10516573a667ba7b,[.ray 10 11]), (unpack 8 0x10516573b776ab6a,[])],
    [(unpack 8 0x40546573a667ba7b,[.ray 10 11]), (unpack 8 0x40546573b776ab6a,[])],
    [(unpack 8 0x105173679556a995,[.ray 9 10]), (unpack 8 0x10517367a6659aa6,[])],
    [(unpack 8 0x405473679556a995,[.ray 9 10]), (unpack 8 0x40547367a6659aa6,[])],
    [(unpack 8 0x102351629556a995,[.ray 9 10]), (unpack 8 0x10235162a6659aa6,[])],
    [(unpack 8 0x234054629556a995,[.ray 9 10]), (unpack 8 0x23405462a6659aa6,[])],
    [(unpack 8 0x105165a69a5965a6,[.ray 6 9]), (unpack 8 0x105195a96a5695a9,[])],
    [(unpack 8 0x405465a69a5965a6,[.ray 6 9]), (unpack 8 0x405495a96a5695a9,[])],
    [(unpack 8 0x10235162a6652632,[.model [15,13] [false,true,false,true,false,true] false 11,.short [7,5,1,4,3],.short [7,5,1,4,3]]), (unpack 8 0x10517367a6657637,[.short [7,5,1,4,3],.short [7,5,1,4,3]]), (unpack 8 0x10518c98a99589c8,[.model [15,13] [false,true] false 5]), (unpack 8 0x1051dc9da995d9cd,[])],
    [(unpack 8 0x23405462a6652632,[.model [15,13] [false,true,false,true,false,true] false 11,.short [7,5,1,4,3],.short [7,5,1,4,3]]), (unpack 8 0x40547367a6657637,[.short [7,5,1,4,3],.short [7,5,1,4,3]]), (unpack 8 0x40548c98a99589c8,[.model [15,13] [false,true] false 5]), (unpack 8 0x4054dc9da995d9cd,[])],
    [(unpack 8 0x10216273a6672612,[.model [12,2] [true] true 6]), (unpack 8 0x10516573a6675615,[])],
    [(unpack 8 0x73675695a96a5695,[.ray 5 9]), (unpack 8 0x7367a69a5965a69a,[])],
    [(unpack 8 0x23625695a96a5695,[.ray 5 9]), (unpack 8 0x2362a69a5965a69a,[])],
    [(unpack 8 0x8c985965a69a89c8,[.model [] [false,true] true 15]), (unpack 8 0xdc9d5965a69ad9cd,[])],
    [(unpack 8 0x23625695a96a2632,[.model [] [false,true,false,true,false,true] true 7]), (unpack 8 0x73675695a96a7637,[])],
    [(unpack 8 0x8c98a96a569589c8,[.model [] [false,true] false 7]), (unpack 8 0xdc9da96a5695d9cd,[])],
    [(unpack 8 0x105195a96a561501,[.model [] [] false 7]), (unpack 8 0x405495a96a564504,[])],
    [(unpack 8 0x2362a69a59652632,[.model [] [false,true,false,true,false,true] false 15]), (unpack 8 0x7367a69a59657637,[])],
    [(unpack 8 0x105165a69a591501,[.model [] [] true 15]), (unpack 8 0x405465a69a594504,[])],
    [(unpack 8 0x105173679556a96a,[.ray 9 10]), (unpack 8 0x10517367a6659a59,[])],
    [(unpack 8 0x405473679556a96a,[.ray 9 10]), (unpack 8 0x40547367a6659a59,[])],
    [(unpack 8 0x102351629556a96a,[.ray 9 10]), (unpack 8 0x10235162a6659a59,[])],
    [(unpack 8 0x234054629556a96a,[.ray 9 10]), (unpack 8 0x23405462a6659a59,[])],
    [(unpack 8 0x4073675684459884,[.ray 8 9]), (unpack 8 0x4073675695548995,[])],
    [(unpack 8 0x2340625684459884,[.ray 8 9]), (unpack 8 0x2340625695548995,[])],
    [(unpack 8 0x2312405184459884,[.ray 8 9]), (unpack 8 0x2312405195548995,[])],
    [(unpack 8 0x1051736795561501,[.model [13,13] [] false 7]), (unpack 8 0x4054736795564504,[])],
    [(unpack 8 0x2312405195541521,[.model [14,0] [] true 6]), (unpack 8 0x2340625695546526,[])],
    [(unpack 8 0x1023516295561501,[.model [15,11] [] false 7]), (unpack 8 0x2340546295564504,[])],
    [(unpack 8 0x1051458498594584,[.ray 4 8]), (unpack 8 0x1051958948549589,[])],
    [(unpack 8 0x4073675684459859,[.ray 8 9]), (unpack 8 0x4073675695548948,[])],
    [(unpack 8 0x2340625684459859,[.ray 8 9]), (unpack 8 0x2340625695548948,[])],
    [(unpack 8 0x2312405184459859,[.ray 8 9]), (unpack 8 0x2312405195548948,[])],
    [(unpack 8 0x4054152162237662,[.ray 6 7]), (unpack 8 0x4054152173326773,[])],
    [(unpack 8 0x1023622132267332,[.ray 2 7]), (unpack 8 0x1023622176376276,[])],
    [(unpack 8 0x1023622132267367,[.ray 2 7]), (unpack 8 0x1023622176376223,[])],
    [(unpack 8 0x2312511021327367,[.model [] [] true 12,.short [7,5,7,3,5]]), (unpack 8 0x7367261251102162,[.short [13,1,10,0,5]]), (unpack 8 0x73678c48544084c8,[])],
    [(unpack 8 0x4054152173675662,[.ray 1 2]), (unpack 8 0x4054736726126551,[])],
    [(unpack 8 0x7367261251652612,[.ray 1 2]), (unpack 8 0x7367561521625615,[])],
    [(unpack 8 0x4054152173675615,[.ray 1 2]), (unpack 8 0x4054736726126526,[])],
    [(unpack 8 0x4054736726120140,[.ray 4 5]), (unpack 8 0x7367261251104551,[])],
    [(unpack 8 0x4054736726120115,[.ray 4 5]), (unpack 8 0x7367261251104504,[])],
    [(unpack 8 0x4054152162237637,[.ray 6 7]), (unpack 8 0x4054152173326726,[])],
    [(unpack 8 0x1021622312014054,[.model [] [true] true 12]), (unpack 8 0x4054152162231251,[])],
    [(unpack 8 0x2312511021156221,[.ray 1 6]), (unpack 8 0x2312511065265165,[])],
    [(unpack 8 0x1021622312265165,[.ray 2 5]), (unpack 8 0x1021622356156221,[])],
    [(unpack 8 0x2312511021156256,[.ray 1 6]), (unpack 8 0x2312511065265112,[])],
    [(unpack 8 0x4054152162561521,[.ray 1 2]), (unpack 8 0x4054652612516526,[])],
    [(unpack 8 0x1021622312265112,[.ray 2 5]), (unpack 8 0x1021622356156256,[])],
    [(unpack 8 0x1023511201154054,[.ray 1 4]), (unpack 8 0x1023511245045110,[])],
    [(unpack 8 0x2312400154154054,[.ray 4 5]), (unpack 8 0x23128c48544084c8,[])],
    [(unpack 8 0x1023511201154001,[.ray 1 4]), (unpack 8 0x1023511245045145,[])],
    [(unpack 8 0x1023511201152132,[.short [7,5,1,8,0],.ray 1 5,.ray 1 5]), (unpack 8 0x10518c48044584c8,[.ray 1 5,.ray 1 5]), (unpack 8 0x2312511021150132,[.short [6,0,6,4,3]]), (unpack 8 0x8c485415400184c8,[])],
    [(unpack 8 0x1023511201152110,[.ray 1 5]), (unpack 8 0x238c4854154084c8,[])],
    [(unpack 8 0x2312400154152140,[.ray 4 5]), (unpack 8 0x238c4854408445c8,[])],
    [(unpack 8 0x2312400154152132,[.ray 4 5,.short [7,5,1,4,4],.ray 4 5]), (unpack 8 0x2312511021324504,[.ray 4 5,.short [5,1,6,3,0]]), (unpack 8 0x40548c48044584c8,[.ray 4 5]), (unpack 8 0x8c485440844504c8,[])],
    [(unpack 8 0x73678c98a9ba7ba6,[.ray 6 11]), (unpack 8 0x738c98a96ab776ab,[])],
    [(unpack 8 0x4054738c4804b7ab,[.short [5,8,0,9,7]]), (unpack 8 0x738cb7ab9a5998a9,[])],
    [(unpack 8 0x4054738c48b7ab9a,[.short [13,0,0,9,7]]), (unpack 8 0x40738cb7ab9a5998,[])],
    [(unpack 8 0x105173678c98a665,[.short [11,1,1,7,0]]), (unpack 8 0x105173678c98a995,[])],
    [(unpack 8 0x405473678c98a665,[.short [11,1,1,7,0]]), (unpack 8 0x405473678c98a995,[])],
    [(unpack 8 0x102351628c98a665,[.short [11,2,0,7,0]]), (unpack 8 0x102351628c98a995,[])],
    [(unpack 8 0x234054628c98a665,[.short [11,2,0,7,0]]), (unpack 8 0x234054628c98a995,[])],
    [(unpack 8 0x1051658c9859a665,[.ray 6 10]), (unpack 8 0x10518c98a96a95a9,[])],
    [(unpack 8 0x4054658c9859a665,[.ray 6 10]), (unpack 8 0x40548c98a96a95a9,[])],
    [(unpack 8 0x105173678ca66576,[.short [12,0,1,4,3]]), (unpack 8 0x1051738c98a99589,[])],
    [(unpack 8 0x405473678ca66576,[.short [12,0,1,4,3]]), (unpack 8 0x4054738c98a99589,[])],
    [(unpack 8 0x102351628ca66526,[.short [12,1,0,4,3]]), (unpack 8 0x1023518c98a99589,[])],
    [(unpack 8 0x234054628ca66526,[.short [12,1,0,4,3]]), (unpack 8 0x2340548c98a99589,[])],
    [(unpack 8 0x405473678c4804a6,[.short [6,6,1,9,7]]), (unpack 8 0x73678ca69a5998a9,[])],
    [(unpack 8 0x234054628c4804a6,[.short [6,6,1,9,7]]), (unpack 8 0x23628ca69a5998a9,[])],
    [(unpack 8 0x10235112018c98a9,[.short [4,9,0,9,7]]), (unpack 8 0x238c98a96a5662a6,[])],
    [(unpack 8 0x7367568c98a96a95,[.ray 5 10]), (unpack 8 0x73678c9859a6659a,[])],
    [(unpack 8 0x2362568c98a96a95,[.ray 5 10]), (unpack 8 0x23628c9859a6659a,[])],
    [(unpack 8 0x8c985965a69a5965,[.ray 5 6]), (unpack 8 0x8c98a96a5695a96a,[])],
    [(unpack 8 0x1051658c9859a69a,[.ray 6 10]), (unpack 8 0x10518c98a96a9556,[])],
    [(unpack 8 0x4054658c9859a69a,[.ray 6 10]), (unpack 8 0x40548c98a96a9556,[])],
    [(unpack 8 0x102173328c98a96a,[.short [13,1,10,0,7]]), (unpack 8 0x10218c98a96a7662,[])],
    [(unpack 8 0x238c98a96a763762,[.ray 2 7]), (unpack 8 0x738c98a96a263267,[])],
    [(unpack 8 0x102351128c98a96a,[.short [13,0,0,9,7]]), (unpack 8 0x10238c98a96a5662,[])],
    [(unpack 8 0x405473678c48a69a,[.short [12,1,0,9,7]]), (unpack 8 0x4073678ca69a5998,[])],
    [(unpack 8 0x234054628c48a69a,[.short [12,1,0,9,7]]), (unpack 8 0x2340628ca69a5998,[])],
    [(unpack 8 0x8c48544084459884,[.ray 4 9]), (unpack 8 0x8c48544095548995,[])],
    [(unpack 8 0x736756458c985984,[.ray 4 9]), (unpack 8 0x7367568c48955489,[])],
    [(unpack 8 0x236256458c985984,[.ray 4 9]), (unpack 8 0x2362568c48955489,[])],
    [(unpack 8 0x231251458c985984,[.ray 4 9]), (unpack 8 0x2312518c48955489,[])],
    [(unpack 8 0x8c48544084459859,[.ray 4 9]), (unpack 8 0x8c48544095548948,[])],
    [(unpack 8 0x102173328c985965,[.short [13,1,10,0,7]]), (unpack 8 0x10218c9859657662,[])],
    [(unpack 8 0x1021738c98591501,[.short [7,4,2,7,1]]), (unpack 8 0x7367268c98596576,[])],
    [(unpack 8 0x238c985965763762,[.ray 2 7]), (unpack 8 0x738c985965263267,[])],
    [(unpack 8 0x102173678c985915,[.short [11,2,0,7,1]]), (unpack 8 0x107367268c985965,[])],
    [(unpack 8 0x1021628c98591521,[.ray 2 6]), (unpack 8 0x108c985965265165,[])],
    [(unpack 8 0x23128c9859652651,[.ray 1 6]), (unpack 8 0x23628c9859152156,[])],
    [(unpack 8 0x1021628c98591556,[.ray 2 6]), (unpack 8 0x108c985965265112,[])],
    [(unpack 8 0x1051658c98591501,[.model [12,13] [] true 8]), (unpack 8 0x4054658c98594504,[])],
    [(unpack 8 0x736726125110218c,[.short [12,2,9,1,7]]), (unpack 8 0x7367268c48544084,[])],
    [(unpack 8 0x108c485465514584,[.model [14,0] [true,false,true,false,true,false,true] true 6]), (unpack 8 0x108c985965519589,[])],
    [(unpack 8 0x10518c4804104584,[.ray 1 5]), (unpack 8 0x231251102115328c,[])],
    [(unpack 8 0x102351120115218c,[.short [12,1,0,8,0],.ray 1 5,.ray 1 5]), (unpack 8 0x1023518c48044584,[.ray 1 5,.ray 1 5]), (unpack 8 0x231251102115018c,[.short [6,6,0,4,3]]), (unpack 8 0x238c485415400184,[])],
    [(unpack 8 0x231251102132458c,[.ray 4 5]), (unpack 8 0x40548c4804458440,[])],
    [(unpack 8 0x231240015415408c,[.ray 4 5]), (unpack 8 0x23128c4854408445,[])],
    [(unpack 8 0x231240015415218c,[.ray 4 5,.short [12,1,0,4,4],.ray 4 5]), (unpack 8 0x231251102145048c,[.ray 4 5,.short [6,6,0,3,0]]), (unpack 8 0x2340548c48044584,[.ray 4 5]), (unpack 8 0x238c485440844504,[])],
    [(unpack 8 0x102173328c485465,[.short [13,1,10,0,7]]), (unpack 8 0x10218c4854657662,[])],
    [(unpack 8 0x1021738c48541501,[.short [7,4,2,7,1]]), (unpack 8 0x7367268c48546576,[])],
    [(unpack 8 0x238c485465763762,[.ray 2 7]), (unpack 8 0x738c485465263267,[])],
    [(unpack 8 0x102173678c485415,[.short [11,2,0,7,1]]), (unpack 8 0x107367268c485465,[])],
    [(unpack 8 0x7367261251108c48,[.short [11,3,8,2,7]]), (unpack 8 0x736726128c485440,[])],
    [(unpack 8 0x1021628c48541521,[.ray 2 6]), (unpack 8 0x108c485465265165,[])],
    [(unpack 8 0x23128c4854652651,[.ray 1 6]), (unpack 8 0x23628c4854152156,[])],
    [(unpack 8 0x1021628c48541556,[.ray 2 6]), (unpack 8 0x108c485465265112,[])],
    [(unpack 8 0x10518c4804104551,[.ray 1 5]), (unpack 8 0x2312511021328c48,[])],
    [(unpack 8 0x1023518c48041045,[.ray 1 5]), (unpack 8 0x2312511021158c48,[])],
    [(unpack 8 0x1023511201158c48,[.short [11,2,0,7,1],.ray 1 5]), (unpack 8 0x102351128c480445,[.ray 1 5]), (unpack 8 0x238c485415400112,[])],
    [(unpack 8 0x231251108c480445,[.model [13,1,10,0] [] true 2]), (unpack 8 0x23128c4854400115,[])],
    [(unpack 8 0x405415018c485440,[.ray 1 4]), (unpack 8 0x40548c4804104551,[])],
    [(unpack 8 0x2312400154158c48,[.short [11,1,1,8,0],.ray 4 5]), (unpack 8 0x231240548c480445,[.ray 4 5]), (unpack 8 0x2312511045048c48,[])],
    [(unpack 8 0x405415018c485415,[.ray 1 4]), (unpack 8 0x40548c4804104504,[])],
    [(unpack 8 0x40849859458c9884,[.ray 5 8]), (unpack 8 0x4084988c48548995,[])],
    [(unpack 8 0x10514584988c4854,[.model [] [false,true] false 12]), (unpack 8 0x4084988c48041051,[])],
    [(unpack 8 0x40849859458c9859,[.ray 5 8]), (unpack 8 0x4084988c48548948,[])]]⟩

def page1 : Sheet := ⟨2556,4185100152672745114,3742401176631676633,18338573370734127844,
  0x1a80000000e898522c020a44801000000028178300c01318bc4c00098744a190015408360e8b4682e170c8000518050000e1e0780806148a4400d3183c1c0d0b8c4020917818220f1101476020f834783c00000400000000083900000e009000786c240b124603610010d83b0b0cc000006800740002834702b1000800260a0003c000000c8c000009062581280000221f8307026170d81e000f0003200080480047090f8601b14800000b0706474000707000390000034260c0000c0017888d8000d8e872261d0dc0000000005c0a0008c74240f8fc26391c050a27e1300000200e8500000000704c311f0000a30180003c000c0e86e25000e41c2506150002900050be3c168280000000901c3e080c4ec3900068501e048c80000000286209000001e000009876341408c0a25078006400050282a4b0d8002653000640038001b8d400131dc10000e89c6c1b1a8640200098683612000980c0a1d8c87668149e8503b1e8004e280001c3805070d41e010a0c824000c82c00200e840007c188d06000168304235060845a321e02c5a26008007447160001200040dc445f088e8003a078d000060c154321a178c8343e1b000263106124b6003a050000d000ec0010011c8342314198003b1407c602410000481910024000000024003f000a04e0d1a8f4622e0005842062e0ac00003c0b8360c1a000261e000e47000000003a381b0002600138784003000f8483f0008444193d0703600040043a2e000000043110004817148643404188003c0e10890043c1507c58001d00c022a0400060000000000260c800c8000c8241a01040000035000a0b40012800005e138cc6e150c8c85012000540a271407458140e89834000b86c1e311b86412240a8005800048007e07170d03c001901c6600058840400210c4002d110e06617000509212000f04636000002e56100004800120f400081005800000005c0a2b0004454011d86c000e0000034310d89c3c20000141e3118800d2000c800001d1480046190b8004a1f001a8001d010946e000a8d83e19000001a08000c800043c85400200001800240d8a00009180b024543d0681c2e000001433040006803000b83439000007e06098000031038980034090300013030a42e310a0004a1d0085cd82800000000000080682a0008400000003c3c193c0540c2f000742400138787a22140947000360440000000003a3a000ecb83b1084c3e001f0ec062300000763400080003019104403c0f8c01647140f4203c0004066003d8e07023018e02000010003a1a18800121d1d8300e211280028040b83800000909400000d058000b140e8d41d0e0004e350008c6238000e8563a000d4b200079983010020dca231068b84e151b8902400010006e00030a8181e1b0ec58270e80064310000000000b0d8ac0b190007a1f058bc0e6a000201a2c000e820150691c00100005c00262f804002f00000423f0f9e862091f858541d0280036000d8ac000013040de23000f47000090385c000b8103e170400c0013218845e0d069d4ce0a131fcd600160b40c0a000686a191580014390a0e832100008c6e2a008007a00000ac3c5d0c074000d0a9f0220e0000000240f0300038180840002031d05200009c400350e14cd625028383a06079d80020248b4921d1688c8c4e1b800006c1f0e87c00000384c10020046e3a0004c3a201f9e42a0023808000107000101d1b89804160f86c005d0f0684e3a1b808e200000e800130d008000000000460b10000480e0908c7c00190004469000004a3c001180e081087818111b9601439000dc000819058122e169385813148dc2e160005c1405158d01c2c0e0743e000900000190f0b012001a8f05605080002e3d108a400151f830003e00000fe2d13094301d1400048010304c763614188f4250b00000000c0f80c001608852223905c00571f864647b0c9981624050e47a000f07c2004030007212150d06c0007800fc3b0d8f448001b02c00300c88000170f0d07460000087a31080884a17100fc34280004c002a1e8383600000680023000c0680316070081a07800003a19080461018800021900038107a09828762b000000c1b2e000001b0d8000048038006c0600158002d060cc1600120fc502b0f0002c1f0a0cc322a000002439068b016000b000260416960f800000e4003d1589034170207c001e00000561f000b0621100068000c12844003805894002a178301451000ac00381d0f06e310a000b433000b4000a0001438001e8780c2300000820d00070401f1c820321e13880141e0f0f00000000443e1d000004a00021283e001d8005819068cc220a1b82008321c0703a030b0885c34000005e00380dc1410120900a4c0016c08041106000261b074521e000dc6a0e00000521e020f00018118f4220b168642434000440034000402c2705810bc33048505200078900077008a80a001e000006d110780000038746a00000c84a1d08800001f1489412182a8b8962b360006a1e000a400100006c400504800361a001e04c361580c341a0006c781100074640910800660a0e0fc00391b0f4aa340e8a0003d050fc54360d0a4006d0988c2c1d0007ca66e20000741c0d0a4001d130dc2a0f1a8000074220f000001e96800003a000a03a0006c7e4c0b87020232786000090a13400060000030721584c667a16000726b010dc26200e018f2130d8fc501b290e8641737080021d000002c01308306a46000ec660b03000747f11824000000000cc1917000000b240080c00248f8020c0019462270680014131600c081f1883c4a0003864b8020400c5e28000005e0b1c0002e513504c2a390f0401400028640000000006400148dc3000150e812000e80c221f00000282c0003c6a1b180e038240e0c40030048000012000c8262e0901c6a230e8006e0a368a00037080000004000008e001f000002f000140a080d90460001d85c6e1d030c800000f000161a0c824541b158d0480b0705c7a3700000000000000003a0a86422072104c082a11000002d000dc2a00040002008010241a071a0dc1a491a01c0035060005808000104e0c000fc00040e0181800000c8163f1f89866001a8000000000d06c1a00078cc23000c85c3e000680000001c466000a8745200128b83412000e070160b15c3c2521858000018000000e0408c00000d0483a003e0e400361a01c7e081389800630003c02143f8006c15368847a00000504a3e000606e003c8e05033258d856130c07c483b1c00400170684c662a138a068001209c5e0017800440000000fe1f150001232110341e3d00088782a000b00000000f4f02013100000d1e8cce210150ac0e4c04068001d141305400000645000169480002180cc0000000001210040f80028000445422018286c2e1f84c2a051900004000500c006615060583300094bc1e158d81c2f1e87400551480000000e0a8463a0b800123a2e05c5c4b1e80000280a09400002388c121f1c918001115800280a13078221f158100e37230643a59040e0360b1d9886e00028f46e2c0406c2e3c0c800780d210244c340f0007423030587e2e000143800000000038358c0a61c0000060002208c560025068301000000063200014543a0004056001c0600e7700000940e0005820230e0e46422100b400010a040c2150f800000c00000002a0300000000b1bc0036000c00026000e8da130b0a80000038f4680000094360b0c83c74001e0ac5424198e44600020006c120f0c0ec430900000000b8084e001c8e810523d00000003798c00060c800765100134463f0586c5400188780000168c858111704c2404000c01e0d000340000000745e3d0009800090e8000a001d87c5a19058081a3c13000000b2a800001e07800300015058360000068000e1c1301a17118805833188fc601c1489852141e1441c09000002c28000000057170e022371185816001500000001c8001e230881418000003c4c28001b4700000000004e09114d2001b0003a290c0000011,
  0x281e00148e4500f0c8640a0114000562a1706866210007400090f8346e001b8601a3c1e0a85406198000037340fc0802000e400163b800003b17000ce3e1c0840c10098005a1900000162b000006a48000b40600038706c04361e8000408968521f020cc000014004d6000f858661f1486430000003462590a06000000b0005a070c80042210d800180b0004c3e06000004c0b00000682f00000002a000b0002e000002e30070007a0400004660f070e40009110f4005f090a0000b0a8002600000e412030d8002048018f05e0a169f40c34149ac62000904c220f180685433000406c1f1c0a4743d04804002f0000078001585c1e4c06908000d00004003000000000d139c01613150384000378a8340d0000078000003c3608288005a000b068640302088001a000cc52000e86400200e8d452220d03c183c1f800003a15844600008808000200000000d100e0003f000f478111a8cc06280c8940012000000009270180000110d00000048e0002d071386c003502400230005c14000a08450191f00000080807c540e1500038222d8e40004190e0d600000602c171303c000b0003c34690004c502a0008800000e0981413058d40010069e42a27070506820340000029180000000000c01e000f808262a14000740000058005d000e4461712000000f000007c39000e04a060b80078060000002100000064240082c002700000186f008000000128cc0c00000007a0e040b0680d000ac000d108b8402f000000000110005c181a00868281480066001782c78310000010070f8780035000d80a19188b85c3b0204c2a2c1189c2e001c0e000001d8001c4913058001b000a800081f8504800160180028150d4e058060b0080a3c8d80e360d8007c1f078a0020000020401700000b4140004c8e1b000ec7e1b000186c0c0006400000000000001609c2a0000020600a0e0081e241587424101880000231c0000000088e00c000000012001800030001f800760c128580413238004a2f1f844001d160bc00000a044001e2e000b236260006e040300000171a0b05a4e000002821000002c00000c04e17000e0003d0987800001c838e8000003c007d028604a07000584a2e0e8a4367d001a400001a8fc08000009426000c8000c1d0f0a876000005c5000000705e3100020da19020007a15000005a321b8b00007038d42034378004400180e46a3800038280000088c64a001c078001481c1200150000a001d06460010206c0000158dc502d0581000160f8f0001d1a00000001e0a4002200008482e000002200070004e190017408000006848290608c2200000b0583e138c034343c0442e1d1b070083a000e400000003c5e5c1f8003604008001621000a09a03028005e00168c000000a05c3a06000087200000c474060086028392f86844111508000451d800aa000008c54000b8a00015049981c00238006e30179680046010a8040a10068740f0013c5814099a00000190300000000cc203f0d00012350999c000500000a0360e0b4000a0010c0000149300200000003c451e100103d06884663f1d00000001405c003f000000c3a1c8003411180d4001909080882f0f8000a3f020048400000b0001b0a8645e000007066361c820680c05034602c0d86802350f840367419000f400000e45e28118f0001d140d45a0f1a8002e010000000250c80042130004800271d090101a068004a28048001600000a8001c000b41a6f1784c320008038002f110b83a00000e806220002c0000108009c00080641e001207c1a3e1d02c6811000e8003016058000c018001e10140003c3700034324e058d06e00000340023198583c1f14000aa3c000c40e000480068001e0442a0f0014048141c06c0036198b80000000280c2a1d88072000000c003a2f8007000238401600028002800060d0126b00000981e000486a0007800142a0a8000000058bc3c65130b86c3c000001810000b060390a800660000020420e070e424191900000001b870e63b0003c0000161b44c38160005200080d44a000d8001a000005c00000a9a80a3e168bc6e04161286800090c82a12000003609000002a1d0286c0039160987628118649e1e180a0d605280005c0100050441f1f8e86826000281e34178986c6b0686800050c0a41400060c46c2c1d8e09c0013094003c000880029018407400380c41c000019c800a0504890280507c00063500000002a0003e2d0b83022180485c00300b0f83c000d83800001c054b8351f0005033029680012000003600179b814000f8c0161a0009c0e09118b804370d80008021d8e866220a8006a000b0b400000000026041e000a200000d4040f1f8004c0e000000014178000000070200034000686c05060d4142a130640000058d45a0d2c8404c3f120a0001517034521f0006c0029178000e38008c8021c00000103e121140008320d8001b000006c330a89400001786c564d1600864581694c7039130e862001b8744a001e8600000038846a262b0002428000002e03000000076000580c2803128681b1d9887019000f0cc150e890883d1607c00371201862390d8000638090f844001c0d020001b0c800241c80000001f0187c0a0000400000a174aa00070f036160680038150a0e89c381e8003e02000fc00142d0085a120003400000c0e8380000000001d2f80c4410180240e001b800ea140f80458003e8540007000740000000603a78008000017069f8602f081880000160e4001f000201c3912000003c1d85c00000e800c800188500000000d00000000000027000781800000a0542e000f48e360f83c600415000260d1d03c7c0e0b8c08a3d1d0b0363d0008818002c8381a0d0008cb866018006c003d16c6660050747c170e0c86e00000e8b6000389c42001c848001c0a1c01842009ec3c75138242e0e000fc3400140d00e0e1b820f4360002c00250107c58281f8fc5e280a800185600000002c0005ce02518104be323b06800220f000002d00000521107800743f290006e240e83026110014060451c8ec52003d0000000000e06e012700066791f890681c000006e00000680000118e44c3909800782613000423c0008c0000000004a251504804600586006000b89c36641e8640a3700028d834268c84c341c8e85208148000032000dc583d1a95c02121c0704600070001036150006c35000941200000344a05178680000000a000301c800f631078007000038343c1b0580000001e8b0623b1e064283b1e0c8001b0e1d400320181c1a000f848000813800000016824642a148f4200f0482c281e000b0003400000de06000002c1b130d0142b0581c601c000340600170c0564e000c01a721305c6e000001c00490000000521b06800382e8000000068f8002f010d82827000003c00058007c301b8f0001000000382200000ba0d000287200000003a080000000001f800001a000906600118005c271a0381a3500888081c160884e00040140000250001e070081830002a0246e151c8143a0c0080000283785c0029168000000091ec880b050000445000a8003902828103f0a0e06e000b8007a3b1c84034001000440313e01c566b0a8240000128005400238001e3e0009c60112708c6c260003800000e0300a25000cc0c00000001a3117088460d0b890601014800b800118cc3a182d84c7e31028c46c0c2187800460004c000012840ba331c018060000044001d1e86c2c28090fc000f1f86000121586c5e2e0016800001c8c4c01c1984836300d87c5c14088340c0d000006229000d8620000000001d001345415001f8000e0986c64250e82000000000012611207452001b82498000002818003680014160014c1a191c00006190607c1200000a40029000b82402000005a1106864003c240007e28001907400001182600001f03e4c0d9300e1303084340b05800940c0700036003f874480d181f00000099e06608070b00000110001016000005c3803838d200010d48400160b400000c8d41408000000027,
  0xf0244e001f89400001a8000037000887c2d0003800280a8848800000c81c041d040744317094b2000e83c00200f18c403a00000003e0484c70000f868d6000005400240680000001b8947401000741a10390241209100b810000709c00000b0741e000007c1a0900000260c22824ec00000ac041d148000017070bc74000e818fc0000054961a0001c321f011a80041130882800000a01200000740000000003a0021050a409000004e37000242e7a001083c000000454760006000321e8d8700000000362b1f8d80038000a07a180800066071085c0000000080034068785e2f00000000212000322b1b80000001e0000000070907e150880050131001484001182458361d8a0003f0009c002c1c800001c1d08c703100000001a078ac5a0a00018d400048ec78120d88c001c1c028000c378641202000b81222000740039008a8f633070e400222e8685225088883400001080000001e40000040d4681610980002e1980054280907800290b9e034001b0e4520008910265a0000000000000000750c8f8000000000001c090e000001b0504e2c1a8005e321983c142819000000d000bc28182c800003510000003e120cc06001c0d0001d168d40032101141a29000002600010001e1d000e022152f8043000000ac762c280600057010f42a011d034e02200084007716800283a080f0362e028141a3c01800941d000c048381608c28111b000382815840022b08800001f160a00003000b478011f8201a00080705438000640c06068a86a2a038bc00051e07c3a141f0bc3c00068e856020000012190001404260007868001c0dc1e1c120a86c0900838501e000dc341e168104a310d8c03600348c04a00128786432188f0001519024ee0010804001e2185c0004108589c2c1f000723e00028a60b07800003019194f200080e40000028ec00000f9c014000a800261514800000a1b0a000200c800c6001b8944820000e0c4001407c223500000641a1980000080482c00351b0001c32000b8080b058fc7e00090b8aa1100004062e3a9f80e300100000001906c5c1e00000003e0c82c00142583c6616018004c0000000660000014e80000098540a000c86e121d0a85404000240016000a44a00000001c00189500036000485419058000002080a83812000006a20070dc0000001f0020d0780030320d054040f00044e80c000006e0800024bc3f32894000014000720005000da16000580051000002a0c00178762c000a05e00100a8720700000000801998480010000340c000882c4300080000e120a06400000900009070cc28290c000263b1702c005d080001a1b0488c4c0019018002500800003600094023e0d0007634061f0143c000d0380d1c0743600070504a11070000e001e864002c0000000000e8d43a3f00000001d038001a00180044200149344620000d8663b0005c001e118d87c2b0c800341e088e84c000002072380006c001f118004651110780041050744c003f0003c0006000c63000000562214018003f000480c12070743842040000a3409800200500028962402808563112048320004088741e0000038001809826000081c280f000d02a000d010540e0e800a800118000021000f40c25000005609170000020088a000123e83436001206c561e000d018030006c483612010001b0000062170386400003e8e000241480458001d034761a0f010d4311b8c800303d07858050700074771b0b8780e000000000080002a001f06400631a044623e1c85c00150009c001e1086c0000138986400000785c350c8005e00000b420000000010010a064023c0e058201c148985a00100700000300d00070000d4000000000002c018005c000902c2c1b1008c522b0e04400060f8006400088f4000016800000000000141d1b0089a040c00072000000000201b8dc081919000c06e000c44c082904c0009150c4001116858000018000003d0f00000291b8200c000011004091b0100000180940000030b00614000a00000150b04801000003c331e00c1400000c00024001440022168a800250a01c6e10188605a5d0203c00001e0509c26308005800070885e0000800001f1c800462b0f0000c1a000004000098746204000342a00210fc3204078d0425c1b80034000a8d07a023608830420700000120002c6c321f968141d098a8220f0f0002c17001ac00280006c6c3d1c8000600081b800313f0b80e59088f05416000c874190f0d43e300680000050002c982f1080026670003800200080076093800014333207c3e340986c5e3d000d85e00198980022140007c34000004037000003a00000000800150581676000300e1d06068002717050642806004ac1900120502d0485044001b988361f00040000016084380001848500001000583f140943418178000025000dc2e000b8380011138004a22000007a0a17800182c0d1bc0033188006a00000003a420f0fc1c02000006600219ec0000150002e000080000001b8007e00001e84c05380080020040e40000100d07e03000b46600138bc6a320002000241b878001a2c80034091e0f02e000007c3e001f000003a0d00024330000062170000c00001a8000e10000001e000f9cc001016044142102090000000000483d1a8000034000a80034291183600000005e3e1500058260b00000151c0a83a000006808000b800e4000003c4800078dc022a1b06c3e020001876001680034000f0702e2a138006e011c0c842000799c0a2020800007602064500024860442e001640076000806e2f000a42e00190447e05000000229001885c34000ac000b000a04c001c09c0a38000c0fe150000000000e0040008340001e2d1089c0023000003a350a8001c001180000390c800641100000be050004c02000c8286e563003400070a83cf600108fc0000090000000198d05617000000e213583c00001c004b6000002c0051158e80000000007a35178a400080c87c7c000006c00012483c00001a8ac2200108004c6f1e1b4e2001d8906e0028000a23919098b21900000640300034000300074a83b1006c62250109000270000000360a06428631c8a03c000e800107217800000d0308400180002c04000585c0000000005600000a0001f118001a3800194da310001cae2800000000000000c6001f800001c100001c3a1c020222511000003f00000422813020000000098007913848740000074003d1f8dc00160f84c00000c0843801070f03800050f40a10010900000198281428190680025000747600150443e3e0900012191c06466322f8942c00000206c00000f0001700000500d38800000a190cc000215148002b0008c0004000e43c1a0000c7a141c0d4001112098422d00010682c07800303a160001c2f0f0003e0302800aa022c19c0c32001347e3c16800ac00150185e3a0b11c00300006c3c0613800280e11800483f148000000130446e22238d400123804442071d03c22120c8000c000e060000a20850680000000f63f001e8000c0d890040f1d8b800001080020641c8cc743b0f19000210004c6c05090100a271a0007800040003a000f8009622338503a1e13800002200030000a089b0523c0004844051706c00001d8e0246a320002e1a1e0f000250d808000a1c0006e100082478020a0d45400000cc002100080983e050ac3200010947600000e4481d1e8b85200148b8000a0000000001f8b41409000681205030b4003f0d800e6001985800331b800ee04040940000198d010000501c28000d8005c0015800063707024002d00000341719874041d0000000001a0700031000005c31070942821000b4180b0e8005a000a8e86a00028580001050780806000001c23380ec0000158fc00212f05800793983c006a1f8340200000e8720e000240019018cc1c2511818003c098cc005a2987c4c00000c42a0d0e96c1c06048ec44000003c1e360a02c2200000a02c3a0c000125e00000f6381f8003e240008870001906c06011c028082c100ac48290f9303228,
  [
    [(unpack 7 0xdc9da9eade9da9,[.ray 9 10]), (unpack 7 0xdcedae9ad9edae,[])],
    [(unpack 7 0x10518c95d998cd,[.ray 8 13]), (unpack 7 0x10519589dc9dc8,[])],
    [(unpack 7 0x40548c95d998cd,[.ray 8 13]), (unpack 7 0x40549589dc9dc8,[])],
    [(unpack 7 0x4054dc9d894895,[.ray 5 8]), (unpack 7 0x4084dc9d594598,[])],
    [(unpack 7 0x1023622132dc9d,[.short [4,7,0,7]]), (unpack 7 0x10dc9d59655195,[])],
    [(unpack 7 0x10236221dc9d59,[.short [11,0,0,7]]), (unpack 7 0x1023dc9d596551,[])],
    [(unpack 7 0x23124001dc9d59,[.short [11,1,8,0]]), (unpack 7 0x2312dc9d594551,[])],
    [(unpack 7 0x10dc9d59450451,[.ray 1 4]), (unpack 7 0x40dc9d59150154,[])],
    [(unpack 7 0x7367a6ba7b67a6,[.ray 6 10]), (unpack 7 0x73b7ab6a76b7ab,[])],
    [(unpack 7 0x40549589485495,[.ray 5 8]), (unpack 7 0x40849859458498,[])],
    [(unpack 7 0x40736756955465,[.short [10,1,0,7]]), (unpack 7 0x4073678c9884c8,[])],
    [(unpack 7 0x23406256955465,[.short [10,1,0,7]]), (unpack 7 0x2340628c9884c8,[])],
    [(unpack 7 0x23124051955415,[.short [10,0,1,7]]), (unpack 7 0x2312408c9884c8,[])],
    [(unpack 7 0x4084988c4889c8,[.ray 8 9]), (unpack 7 0x408c9884c88948,[])],
    [(unpack 7 0x10235165763762,[.ray 2 7]), (unpack 7 0x10516526733267,[])],
    [(unpack 7 0x23405465763762,[.ray 2 7]), (unpack 7 0x40546526733267,[])],
    [(unpack 7 0x10217367561562,[.ray 2 5]), (unpack 7 0x10517367261265,[])],
    [(unpack 7 0x10736756450451,[.ray 1 4]), (unpack 7 0x40736756150154,[])],
    [(unpack 7 0x10216256152162,[.ray 2 5]), (unpack 7 0x10516526125165,[])],
    [(unpack 7 0x23125165261251,[.ray 1 5]), (unpack 7 0x23625615216256,[])],
    [(unpack 7 0x23124054652651,[.ray 1 6]), (unpack 7 0x23405415622156,[])],
    [(unpack 7 0x10216223122632,[.ray 2 6]), (unpack 7 0x10236221322612,[])],
    [(unpack 7 0x10236256450451,[.ray 1 4]), (unpack 7 0x23406256150154,[])],
    [(unpack 7 0x10235112011521,[.ray 1 5]), (unpack 7 0x23125110211501,[])],
    [(unpack 7 0x407367568c9554,[.short [9,2,0,7]]), (unpack 7 0x407367568c9884,[])],
    [(unpack 7 0x234062568c9554,[.short [9,2,0,7]]), (unpack 7 0x234062568c9884,[])],
    [(unpack 7 0x231240518c9554,[.short [9,1,1,7]]), (unpack 7 0x231240518c9884,[])],
    [(unpack 7 0x10236221328c98,[.short [4,7,0,7]]), (unpack 7 0x108c9859655195,[])],
    [(unpack 7 0x1051458c985984,[.ray 4 9]), (unpack 7 0x10518c48955489,[])],
    [(unpack 7 0x8c485495894854,[.ray 4 5]), (unpack 7 0x8c985945849859,[])],
    [(unpack 7 0x102362218c9859,[.short [11,0,0,7]]), (unpack 7 0x10238c98596551,[])],
    [(unpack 7 0x231240018c9859,[.short [11,1,8,0]]), (unpack 7 0x23128c98594551,[])],
    [(unpack 7 0x108c9859450451,[.ray 1 4]), (unpack 7 0x408c9859150154,[])],
    [(unpack 7 0x40548c48044584,[.ray 4 5]), (unpack 7 0x8c485440844504,[])],
    [(unpack 7 0x107367568c4804,[.short [9,3,6,2]]), (unpack 7 0x736756158c4854,[])],
    [(unpack 7 0x102362218c4854,[.short [11,0,0,7]]), (unpack 7 0x10238c48546551,[])],
    [(unpack 7 0x10236221328c48,[.short [4,7,0,7]]), (unpack 7 0x108c4854655145,[])],
    [(unpack 7 0x102362568c4804,[.short [9,3,6,2]]), (unpack 7 0x236256158c4854,[])]]⟩

def page2 : Sheet := ⟨967,8629262817692893114,7833390063350248217,11362223554943588541,
  0x2800101905c00530d04000001c000e800060006e19000006e151b86c00001d00026241c0003e370a80000301a08c12240c8385a62308c81008000dc0029368084811290f80a18140782400178000200071dc303d1e0b0ca00000786c5f04000007a01008060f00000280000000000632010000a0019c680b110101c0a0e0000000020205a2f000e05822000003a2d118f81a0d308d800030f0e000000d06c7435000884e3c178102c011c038003c000c05c00000580000000003c3c2587c00001e818001e000582c00000e8927317188002c2b0000010078bc181e16868000d0600008170d89c00090003c6617028140c39128a47836310dc000000090542a1a02c1c1c148007200240005a0e1b1346e000080008340e8146a261f0002419300000436000a400000c87866610d0004c270000064001484496391b05c183900074fe2f000ec6425000d8040000074c22a00000303d060900003070b41025131649021140280032001303a2b008004c0e1b040343a0b8006e00000a02601000001430000d4a00e0906c00392605c00000c80800000007c000036000a4580008c9c2b0887062001280400070c97c00330001000120e82c7417168e4501b000d42234000a440311c04c3600118f41a3f3e0fc0a03190580000160000030250b8680000000d0560000c000e000003e0200004422d1889476000d0d46a001c0003e0d1b0846a000b82c7c120002c741e178940029049ec52221a860100f0683400140f8e43a2a0a0948c04000d474430880036061200038240e0005a001c81c7000138c4305b000744e2d000004000268fc341812058c24f138bc38271d82c660b000fc1c101d800322b128b80039360d06a0009000206d008a40000000041e001981c5839340003c14078a842181b0b03a1a0f044020e080a45000028a8402d04158bc1b000d010380006c7235228007c1d2f89c64001183c440b000643800140741e1518058162d000008400170802a1d0508c4c4c0504c2a3a0009c2c28000d43c321a8a424041e000000f0886400171e84c9c05198300039140a8003d0e00000001f00014001f8ac00362386c00150e8004022068d008091d0bc7026030f000703c0e43a00190e47615001e076190004c5a00000645400010fc0200068005600070b400071507c620f00000a400000e4001a1e8d80000131300826000d03211000d800051604c001d1102800340f9b01a00008d0301b0a0dc6c001688c00001c814000001128462d1e03c48000d0343e3d1886c360f080740c00130589c0015038483e11000000b2c024302a0000c76280d82c3a1f0005c7c710a8a00e360c0007e38028a800241c0340017080a458321186cbc000890c5a061980070310008464350580c481f0b1580a0f0e8000000000004a2d180004e0a00138003d028283e13330e000001080006271e058141f0401cfa1c000bc00001e0641e0e12800640f00000400c000385c0a020d43a1c040946a151f8007a3d1e0005c01220b4e827,
  0xbc26153307c12003b8a000001504c5e24128c00025000cc12010004c0000118e808110987c640c3f8e03800121f466171e828606c0a874000901004002100074166f320006a2e000000000060549200030743a06000680000058106400000003800058a000001184c2011098a4821b000583a2b00068125b14000620a01800740b19000622a000006a00080d800341d0180000000081c1b108001a370b80072573f09c0a7f0d8000000180401c01000005a0d190402211068b8c82d030001e0000000080000000003a0000020251985042000f0b00c000003850000b030245f001fc2a00140200000000ec682b1e8ec00031381c0013070781c39120007a000c800fe290e8ccd624090900022268f8620000098001602128ac1e000984e3a080b03270001bc003412194000000178003802000002f128b85c4f338000e00000d800000001c3628000f000002100044371f000001c070b80027078cc000b2a000000200000584c0600002001f0180000248006600000002a110d0000000179901a1a1188c26391a80004250f054081804024163b1a0002813109b8383d000006a000c000183b1c02872021500014001a838fe021b0e42600090ac00000f8dc0017148d0703c00078203f03800bc0001800001706800e200159f03c00000405e0015014761f08850000a150005000000c8501c07800340e070e46816001ec0005208006e15000240000230d0ec1c0e83c4410000b000101b8603a0a1c8eca0320c11c0036028009016260e00024030e4000015800662e2e9707c60000dc00000000000001300054000a02064001e8704c00140005823028004e3d158f012040c8a800070000470251a000641c000a8421200020061b160d04e3d018c8000b3c80c3a0003000001701810344203000f622060c0083f0a8544824050a02e17000082e2d000186e0802800b000000b42c001e000125a0006c0818140006a0a04858521811800002100080701104000043400000000001890102c0489460111085c0039058d4003c0005098000785444352485000000000042000002c68620000000000f0007e0000850523a299a40033028004a29120b46c341c8001430000dc7200008e828001c0c44e29128ac182a000245000110001a771b1142e38120143e00000002c300c9e80639020d01a36000c446370017078121c0f84c1a38068001d00050002e090002c0d0000c007e1f06c6c00138000000000007000020000c2e000ec08000a01436001380c721412800003e148cc7a000000010170c0006236000003000128787a33058b0622a0e0f8340c000186a52000c074001d000583b0b0087e00380dc0034000004026171845a0b0d8002000000c000341584cda090000076571880000240e0101c2518880002200000461c0004c0000148a0601a1c00c28061a0e8926d188d000000c800760a000880024178003a290006c0000000541c000e0600e341b8cc6222358ec0000150cc5e111600c5819000000000140004a1b,
  0xb01600000002a27000f4161d2e8341c150387442001b1c80a1f180c01a1e000bc32191196c5a051c0301c2f0a8000036000dcc04800098001502054000000078000000000260008000000000000787e0a83816351109c00130699c00000800066280f0d42a00058503200188000000110340000000185802168b40019000100033060004c330b0f02e31000a0ee142b8802c08070d8fa001a0f46e153f804000800000002e140d43e000d878dc00100906c2b138e0081a110103000000004c23180b4005e000300000110000800000b06c4b268e42400228183e2d000f800000c1582e03009781a08138d0501e1888c0e001302c34000b8b87c740d8bc1c00000300000000c02028000285a352b878e20f00040000000078000008000003600060103a0206c0022140a05a43000604e000003000000006400271b85c10002786c1a1b0d0b41e2e000309a1d000400025001fc000000000001a00000001d000b40009000743a521e8d46a2f000c000391c804686a07000a8001c84c16000795c261b00000002e0f8243a0e1c8400000000000000288503a3f0000070001b00000180c0a07a590180038230000074003d8c0c2000609034120e8004c0c0f0001600080b010000700caa290c8002607158ac424612058043b1188818001008c281c37840980c158002e0000054840d001740c27000946c001e018dc28228e456280f0c0000a1000008001a8f82000000a868001b0d02c0a19000320004000286c0b0c408193c8a40000150000000000000c00080202c001b0004c00078e06873100809e171382c000000020661a0f814661d00064d2280e014702d010ac1278010001a2d0f0002a2a10004521b000685e00000bcb03527014060c000007e2f00108ee1e000dce212000cc000934000000f0a0dc70210a0e04c3b000d44a0c000806003198e4000000000240000000001c00040641913080026b050000036080b4003e000000e15000002600080a4140000000003a2809c12080d8000610110b42a3f0183c003d00038ba2a1900000031a0b0500019070de09060d000000006800051c8bcb0002c8002a1a260744a180004408000000000011180016002080010000082c4a13000541c211d0bc4039068404211010d80e081d8000007030286c2d340e418320000000510007c6c381c0800a4e128602a000683c2a191b0001c3f0801c0010000004c281a8744000000d45a001408c0014148585e3d190980025120000026030fc78020009c003a0e0d8003b170f4003d178003600228002a34148b83216070007e000300030200003800001b8000e00000007e620a00400000005834030f9085000000585c36000940000000b00c3a1c000043400018c4001100042001b098543f098000000018e80039138c000281f000220f0005c343c0600052343680000001c0000a390d0a01c4e168cc000000168242c12800782700000002e000004000348005c6e128000000110180005060ec0011000bce0111a8582a35,
  [
    [(unpack 6 0x4084988cd998,[.ray 9 13]), (unpack 6 0x4084dc9dc8dc,[])],
    [(unpack 6 0x8c98d9cd8c98,[.ray 8 9]), (unpack 6 0xdc9d89c8dc9d,[])],
    [(unpack 6 0x4084988cd9cd,[.ray 9 13]), (unpack 6 0x4084dc9dc889,[])],
    [(unpack 6 0x102162237662,[.ray 6 7]), (unpack 6 0x102173326773,[])],
    [(unpack 6 0x236276372362,[.ray 2 6]), (unpack 6 0x736726327367,[])],
    [(unpack 6 0x102162237637,[.ray 6 7]), (unpack 6 0x102173326726,[])],
    [(unpack 6 0x102351126551,[.ray 5 6]), (unpack 6 0x102362215662,[])],
    [(unpack 6 0x102351126526,[.ray 5 6]), (unpack 6 0x102362215615,[])],
    [(unpack 6 0x231240015440,[.ray 4 5]), (unpack 6 0x231251104551,[])],
    [(unpack 6 0x105145041051,[.ray 1 4]), (unpack 6 0x405415014054,[])],
    [(unpack 6 0x231251102132,[.short [5,5,3]]), (unpack 6 0x8c48544084c8,[])],
    [(unpack 6 0x231240015415,[.ray 4 5]), (unpack 6 0x231251104504,[])],
    [(unpack 6 0x40548c489554,[.ray 5 9]), (unpack 6 0x408c98598498,[])],
    [(unpack 6 0x40548c489589,[.ray 5 9]), (unpack 6 0x408c98598445,[])],
    [(unpack 6 0x23125110218c,[.short [10,0,3]]), (unpack 6 0x238c48544084,[])],
    [(unpack 6 0x231251108c48,[.short [9,1,6]]), (unpack 6 0x23128c485440,[])],
    [(unpack 6 0x10518c480410,[.ray 1 5]), (unpack 6 0x8c4854154054,[])],
    [(unpack 6 0x10518c480445,[.ray 1 5]), (unpack 6 0x8c4854154001,[])]]⟩

def page3 : Sheet := ⟨356,17689630437451846922,9863413125651751933,130974253421658749,
  0x2038120d0e8000622118000017000642000060744c0f000000024000141600090b85a12090445400168003e1601000002d0004000340000c003700000000f1381c4800000006e1a140007e3709038003a1d00008001300020061c8701c07000b8001e1f04c72171483c5c311a05848000800000001981c2e2c18800001f0c0006a2e068940600168002a2a1e8004a110d8000000000001430000002200030005a3f140bc00281c8005206108e0002e188fc300e130301218000445230050f82e3f128cc402600000541e120a000200c0bc5208000fc02220000000001084800160000056150e8004c24000c47e00018ac78201a80000041783800010b8002a00000b41a18018506e26090002a291d000043b008b82e2e0a8005c111d0d400001f8b05200150d8700e03800740e1e8007c26000000010190102e180a04c1c18000b04e140d0344e20000702c030a000000600048121100024000c00018160a0783c0c300903860191184c7e1d000740006138e00422098000a36000e84c25090681c120d8c06200000200000000004634,
  0xe068006000148ec5a0019800601d0000036000000066300e8ac06171e8001a3f000d4002d1c884000f0e014623d1f07c522a0007c0c050f09c500e008e0001a1a898300013000460000000440d000c8161e00034081d0e0e0000b0e800560c07864143d0c800001b00010002e1f89800000e82456200000052270e86c303b040000000030140023000746c000880c0000000dc0000000385c00000907a3c020400020128743e21008e0261d148800000098903a15038681c350b07c1a180d8105e3e000280028000ec62080d80000321f0000c0002000001f1a800223d0d06474281200062001f8e86800000102604000344c1c180dc0031040e41e00000a05e160000002220b000461a108f40a3c190000a001b0bc46341d00000001d800701b0c0ac0e01000d4641f0b09000000a000341d038005e141186c001907800681b068e45e1f000f8002a00000222300000600e1c800000d000540010120003036080104a090f0004038000ac6436140580807000ac1e15000007a0004800001d1188834161c8000000148684800,
  0xc2600090401c00068e000360d81800020008c162f148d83200048003e00168005812000dc1e3905000481d128d0501e1b0ec003317800000016080241d000e45000000bc54291483802000009c62000d070121a1d058003106800002d1b8901c1f0480000340e00022390780014000003c2e00000100038058f8520c0c8d4003b0902800000d0007e3f1d0003802080dc000f000b80008120004c001d0687225018746000000b80e2c0e86418340780000001680000010c8243e1d038e06033000007e0005800543b118042a0017868083400000603d0c0004a0a0d0005800000646e071e8880e040000052000009c00000787c0419088c8680e0b8001600000b44a0000000001a000483c07110304600000c84c001180c10171584000000e04c7e39000a458150000064361f07c5c2a190a44615178a03e091580000000682800240600000001607452060002c7c02030340028188646a3e0580074381b85c34301009034080d860320b1a0c400001a800620b120005c08038004400048003c12030e004000001044190002c4a34,
  [
    ]⟩

def pages := [page0,page1,page2,page3]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

def beginNode : Node := ⟨depth,seed,holes,allMask,[]⟩
def n0 : Node := ⟨5,0xfed8ba9476050210,0x29,0xff33ffa8ff70ff30,unpack 3 0x8c4854⟩
def n1 : Node := ⟨5,0xfed8ba5976040210,0x29,0xff22ffb0ff60fd20,unpack 3 0x8c9859⟩
def n2 : Node := ⟨5,0xfed8b0a976540210,0x409,0xfe60fd00fe00fe00,unpack 3 0x8c98a9⟩
def n3 : Node := ⟨5,0xfe08bad976540210,0x2009,0xe020f300e600e200,unpack 3 0x8c98d9⟩
def n4 : Node := ⟨5,0xfed8ba9476502010,0x15,0xff11ff98ff30fe10,unpack 3 0x238c48⟩
def n5 : Node := ⟨5,0xfed8ba0976542010,0x205,0xff30fe80ff00ff00,unpack 3 0x238c98⟩
def n6 : Node := ⟨5,0xfed8ba9076542100,0x103,0xff10ff80ff00ef00,unpack 3 0x23128c⟩
def n7 : Node := ⟨5,0xfe0dba9876542100,0x2003,0xf300e800f000f000,unpack 3 0x2312dc⟩
def n8 : Node := ⟨5,0xfed0ba9876042150,0x1021,0xffe0fff3ffe6ffe2,unpack 3 0x231251⟩
def n9 : Node := ⟨5,0xfed0ba9876502104,0x1012,0xfff0fff9fff3ffff,unpack 3 0x231240⟩
def n10 : Node := ⟨5,0xfe9dba0876542010,0x205,0xf220fb00f600d200,unpack 3 0x23dc9d⟩
def n11 : Node := ⟨5,0xf0edba9876542010,0x4005,0xe600d000e000e000,unpack 3 0x23dced⟩
def n12 : Node := ⟨5,0xfed8ba9070542610,0x141,0xff10ff80ff00ef00,unpack 3 0x23628c⟩
def n13 : Node := ⟨5,0xfed0ba9875042610,0x1021,0xffe6fff0ffa0ffe0,unpack 3 0x236256⟩
def n14 : Node := ⟨5,0xfe0dba9870542610,0x2041,0xf300e800f000f000,unpack 3 0x2362dc⟩
def n15 : Node := ⟨5,0xfed0ba9807542610,0x1081,0xffccffa0ffc0ffc0,unpack 3 0x236276⟩
def n16 : Node := ⟨5,0xfed0b0987a542610,0x1401,0xfc04fe60fcc0fc40,unpack 3 0x2362a6⟩
def n17 : Node := ⟨5,0xfed8ba9076502014,0x114,0xff10ff80ff00ef00,unpack 3 0x23408c⟩
def n18 : Node := ⟨5,0xfe0dba9876502014,0x2014,0xf300e800f000f000,unpack 3 0x2340dc⟩
def n19 : Node := ⟨5,0xfed0ba9876052014,0x1024,0xfff3ffe8fff0fff0,unpack 3 0x234054⟩
def n20 : Node := ⟨5,0xfed0ba9076582014,0x1104,0xff01ff98ff30ff10,unpack 3 0x234084⟩
def n21 : Node := ⟨5,0xfed0ba9870502614,0x1050,0xffc0ffe6ffccffc4,unpack 3 0x234062⟩
def n22 : Node := ⟨5,0xfe9dba5876040210,0x29,0xf222fb30f660f020,unpack 3 0xdc9d59⟩
def n23 : Node := ⟨5,0xfe9dba8076540210,0x109,0xf330fb80f500f300,unpack 3 0xdc9d89⟩
def n24 : Node := ⟨5,0xfe9db0a876540210,0x409,0xf660fd00fe00f600,unpack 3 0xdc9da9⟩
def n25 : Node := ⟨5,0xfaedb09876540210,0x409,0xe440f600ec00a400,unpack 3 0xdcedae⟩
def n26 : Node := ⟨5,0xfedba9876540210,0x8009,0xcc00a000c000c000,unpack 3 0xdcedfe⟩
def n27 : Node := ⟨5,0xfed8ba9476500201,0x1a,0xff11ff98ff30fe10,unpack 3 0x108c48⟩
def n28 : Node := ⟨5,0xfed8ba0976540201,0x20a,0xff30fe80ff00ff00,unpack 3 0x108c98⟩
def n29 : Node := ⟨5,0xfed8ba9076542001,0x106,0xff10ff80ff00ef00,unpack 3 0x10238c⟩
def n30 : Node := ⟨5,0xfe0dba9876542001,0x2006,0xf300e800f000f000,unpack 3 0x1023dc⟩
def n31 : Node := ⟨5,0xfed0ba9870542601,0x1042,0xffc0ffe6ffccffc4,unpack 3 0x102362⟩
def n32 : Node := ⟨5,0xfed0ba9876042051,0x1024,0xffe0fff3ffe6ffe2,unpack 3 0x102351⟩
def n33 : Node := ⟨5,0xfe9dba0876540201,0x20a,0xf220fb00f600d200,unpack 3 0x10dc9d⟩
def n34 : Node := ⟨5,0xf0edba9876540201,0x400a,0xe600d000e000e000,unpack 3 0x10dced⟩
def n35 : Node := ⟨5,0xfed8ba9076540021,0x10c,0xff10ff80ff00ef00,unpack 3 0x10218c⟩
def n36 : Node := ⟨5,0xfe0dba9876540021,0x200c,0xf300e800f000f000,unpack 3 0x1021dc⟩
def n37 : Node := ⟨5,0xfed0ba9806547021,0x1084,0xff80ffccff98ff88,unpack 3 0x102173⟩
def n38 : Node := ⟨5,0xfed0ba9870540621,0x1048,0xffc0ffe6ffccffc4,unpack 3 0x102162⟩
def n39 : Node := ⟨5,0xfed8ba9006547201,0x182,0xff10ff80ff00ef00,unpack 3 0x10738c⟩
def n40 : Node := ⟨5,0xfed0ba9860547201,0x1042,0xffccffe0ff40ffc0,unpack 3 0x107367⟩
def n41 : Node := ⟨5,0xfe0dba9806547201,0x2082,0xf300e800f000f000,unpack 3 0x1073dc⟩
def n42 : Node := ⟨5,0xfed00a98b6547201,0x1802,0xf808fcc0f980f880,unpack 3 0x1073b7⟩
def n43 : Node := ⟨5,0xfed8ba9076040251,0x128,0xff10ff80ff00ef00,unpack 3 0x10518c⟩
def n44 : Node := ⟨5,0xfed0ba9876400251,0x1018,0xfff3fff8ffd0fff0,unpack 3 0x105145⟩
def n45 : Node := ⟨5,0xfe0dba9876040251,0x2028,0xf300e800f000f000,unpack 3 0x1051dc⟩
def n46 : Node := ⟨5,0xfed0ba9870640251,0x1048,0xffe6ffd0ffe0ffe0,unpack 3 0x105165⟩
def n47 : Node := ⟨5,0xfed0ba0876940251,0x1208,0xfe02ff30fe60fe20,unpack 3 0x105195⟩
def n48 : Node := ⟨5,0xfed0ba9806047251,0x10a0,0xff80ffccff98ff88,unpack 3 0x105173⟩
def n49 : Node := ⟨5,0xfed8ba9406507210,0x91,0xff11ff98ff30fe10,unpack 3 0x738c48⟩
def n50 : Node := ⟨5,0xfed8ba0906547210,0x281,0xff30fe80ff00ff00,unpack 3 0x738c98⟩
def n51 : Node := ⟨5,0xfed80a90b6547210,0x901,0xf808fcc0f980e880,unpack 3 0x738cb7⟩
def n52 : Node := ⟨5,0xfed8ba9060547210,0x141,0xff10ff80ff00ef00,unpack 3 0x73678c⟩
def n53 : Node := ⟨5,0xfed0ba9862547010,0x1005,0xffccffe6ffccff84,unpack 3 0x736726⟩
def n54 : Node := ⟨5,0xfed0ba9865047210,0x1021,0xffe6fff0ffa0ffe0,unpack 3 0x736756⟩
def n55 : Node := ⟨5,0xfe0dba9860547210,0x2041,0xf300e800f000f000,unpack 3 0x7367dc⟩
def n56 : Node := ⟨5,0xfed0b0986a547210,0x1401,0xfc04fe60fcc0fc40,unpack 3 0x7367a6⟩
def n57 : Node := ⟨5,0xfe9dba0806547210,0x281,0xf220fb00f600d200,unpack 3 0x73dc9d⟩
def n58 : Node := ⟨5,0xf0edba9806547210,0x4081,0xe600d000e000e000,unpack 3 0x73dced⟩
def n59 : Node := ⟨5,0xfed0a098b6547210,0x1401,0xfcc0fe00f400fc00,unpack 3 0x73b7ab⟩
def n60 : Node := ⟨5,0xfe0d0a98b6547210,0x2801,0xf300e800f000f000,unpack 3 0x73b7dc⟩
def n61 : Node := ⟨5,0xed0fa98b6547210,0x9001,0x8080cc0098008800,unpack 3 0x73b7fb⟩
def n62 : Node := ⟨5,0xfed8ba0976500214,0x218,0xff30fe80ff00ff00,unpack 3 0x408c98⟩
def n63 : Node := ⟨5,0xfe9dba0876500214,0x218,0xf220fb00f600d200,unpack 3 0x40dc9d⟩
def n64 : Node := ⟨5,0xf0edba9876500214,0x4018,0xe600d000e000e000,unpack 3 0x40dced⟩
def n65 : Node := ⟨5,0xfed8ba9076050214,0x128,0xff10ff80ff00ef00,unpack 3 0x40548c⟩
def n66 : Node := ⟨5,0xfed0ba9876150204,0x100a,0xfff2fffbfff6ffd2,unpack 3 0x405415⟩
def n67 : Node := ⟨5,0xfe0dba9876050214,0x2028,0xf300e800f000f000,unpack 3 0x4054dc⟩
def n68 : Node := ⟨5,0xfed0ba9870650214,0x1048,0xffe6ffd0ffe0ffe0,unpack 3 0x405465⟩
def n69 : Node := ⟨5,0xfed0ba0876950214,0x1208,0xfe02ff30fe60fe20,unpack 3 0x405495⟩
def n70 : Node := ⟨5,0xfed0ba9806057214,0x10a0,0xff80ffccff98ff88,unpack 3 0x405473⟩
def n71 : Node := ⟨5,0xfe0dba9076580214,0x2108,0xf300e800f000f000,unpack 3 0x4084dc⟩
def n72 : Node := ⟨5,0xfed0ba0976580214,0x1208,0xff30fe80ff00ff00,unpack 3 0x408498⟩
def n73 : Node := ⟨5,0xfed8ba9006507214,0x190,0xff10ff80ff00ef00,unpack 3 0x40738c⟩
def n74 : Node := ⟨5,0xfed0ba9860507214,0x1050,0xffccffe0ff40ffc0,unpack 3 0x407367⟩
def n75 : Node := ⟨5,0xfe0dba9806507214,0x2090,0xf300e800f000f000,unpack 3 0x4073dc⟩
def n76 : Node := ⟨5,0xfed00a98b6507214,0x1810,0xf808fcc0f980f880,unpack 3 0x4073b7⟩
def n77 : Node := ⟨5,0xfed0ba9006587214,0x1180,0xff01ff98ff30ff10,unpack 3 0x407384⟩

theorem parts : openNodes depth 3 beginNode=[n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,n31,n32,n33,n34,n35,n36,n37,n38,n39,n40,n41,n42,n43,n44,n45,n46,n47,n48,n49,n50,n51,n52,n53,n54,n55,n56,n57,n58,n59,n60,n61,n62,n63,n64,n65,n66,n67,n68,n69,n70,n71,n72,n73,n74,n75,n76,n77] := by decide +kernel

theorem portion0 : passes depth pages n0=true := by decide +kernel
theorem portion1 : passes depth pages n1=true := by decide +kernel
theorem portion2 : passes depth pages n2=true := by decide +kernel
theorem portion3 : passes depth pages n3=true := by decide +kernel
theorem portion4 : passes depth pages n4=true := by decide +kernel
theorem portion5 : passes depth pages n5=true := by decide +kernel
theorem portion6 : passes depth pages n6=true := by decide +kernel
theorem portion7 : passes depth pages n7=true := by decide +kernel
theorem portion8 : passes depth pages n8=true := by decide +kernel
theorem portion9 : passes depth pages n9=true := by decide +kernel
theorem portion10 : passes depth pages n10=true := by decide +kernel
theorem portion11 : passes depth pages n11=true := by decide +kernel
theorem portion12 : passes depth pages n12=true := by decide +kernel
theorem portion13 : passes depth pages n13=true := by decide +kernel
theorem portion14 : passes depth pages n14=true := by decide +kernel
theorem portion15 : passes depth pages n15=true := by decide +kernel
theorem portion16 : passes depth pages n16=true := by decide +kernel
theorem portion17 : passes depth pages n17=true := by decide +kernel
theorem portion18 : passes depth pages n18=true := by decide +kernel
theorem portion19 : passes depth pages n19=true := by decide +kernel
theorem portion20 : passes depth pages n20=true := by decide +kernel
theorem portion21 : passes depth pages n21=true := by decide +kernel
theorem portion22 : passes depth pages n22=true := by decide +kernel
theorem portion23 : passes depth pages n23=true := by decide +kernel
theorem portion24 : passes depth pages n24=true := by decide +kernel
theorem portion25 : passes depth pages n25=true := by decide +kernel
theorem portion26 : passes depth pages n26=true := by decide +kernel
theorem portion27 : passes depth pages n27=true := by decide +kernel
theorem portion28 : passes depth pages n28=true := by decide +kernel
theorem portion29 : passes depth pages n29=true := by decide +kernel
theorem portion30 : passes depth pages n30=true := by decide +kernel
theorem portion31 : passes depth pages n31=true := by decide +kernel
theorem portion32 : passes depth pages n32=true := by decide +kernel
theorem portion33 : passes depth pages n33=true := by decide +kernel
theorem portion34 : passes depth pages n34=true := by decide +kernel
theorem portion35 : passes depth pages n35=true := by decide +kernel
theorem portion36 : passes depth pages n36=true := by decide +kernel
theorem portion37 : passes depth pages n37=true := by decide +kernel
theorem portion38 : passes depth pages n38=true := by decide +kernel
theorem portion39 : passes depth pages n39=true := by decide +kernel
theorem portion40 : passes depth pages n40=true := by decide +kernel
theorem portion41 : passes depth pages n41=true := by decide +kernel
theorem portion42 : passes depth pages n42=true := by decide +kernel
theorem portion43 : passes depth pages n43=true := by decide +kernel
theorem portion44 : passes depth pages n44=true := by decide +kernel
theorem portion45 : passes depth pages n45=true := by decide +kernel
theorem portion46 : passes depth pages n46=true := by decide +kernel
theorem portion47 : passes depth pages n47=true := by decide +kernel
theorem portion48 : passes depth pages n48=true := by decide +kernel
theorem portion49 : passes depth pages n49=true := by decide +kernel
theorem portion50 : passes depth pages n50=true := by decide +kernel
theorem portion51 : passes depth pages n51=true := by decide +kernel
theorem portion52 : passes depth pages n52=true := by decide +kernel
theorem portion53 : passes depth pages n53=true := by decide +kernel
theorem portion54 : passes depth pages n54=true := by decide +kernel
theorem portion55 : passes depth pages n55=true := by decide +kernel
theorem portion56 : passes depth pages n56=true := by decide +kernel
theorem portion57 : passes depth pages n57=true := by decide +kernel
theorem portion58 : passes depth pages n58=true := by decide +kernel
theorem portion59 : passes depth pages n59=true := by decide +kernel
theorem portion60 : passes depth pages n60=true := by decide +kernel
theorem portion61 : passes depth pages n61=true := by decide +kernel
theorem portion62 : passes depth pages n62=true := by decide +kernel
theorem portion63 : passes depth pages n63=true := by decide +kernel
theorem portion64 : passes depth pages n64=true := by decide +kernel
theorem portion65 : passes depth pages n65=true := by decide +kernel
theorem portion66 : passes depth pages n66=true := by decide +kernel
theorem portion67 : passes depth pages n67=true := by decide +kernel
theorem portion68 : passes depth pages n68=true := by decide +kernel
theorem portion69 : passes depth pages n69=true := by decide +kernel
theorem portion70 : passes depth pages n70=true := by decide +kernel
theorem portion71 : passes depth pages n71=true := by decide +kernel
theorem portion72 : passes depth pages n72=true := by decide +kernel
theorem portion73 : passes depth pages n73=true := by decide +kernel
theorem portion74 : passes depth pages n74=true := by decide +kernel
theorem portion75 : passes depth pages n75=true := by decide +kernel
theorem portion76 : passes depth pages n76=true := by decide +kernel
theorem portion77 : passes depth pages n77=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by
  change passes depth pages beginNode=true
  apply join_front (k:=3)
  rw [parts]
  simp only [List.all_cons,List.all_nil,Bool.and_self,
    portion0,portion1,portion2,portion3,portion4,portion5,portion6,portion7,
    portion8,portion9,portion10,portion11,portion12,portion13,portion14,portion15,
    portion16,portion17,portion18,portion19,portion20,portion21,portion22,portion23,
    portion24,portion25,portion26,portion27,portion28,portion29,portion30,portion31,
    portion32,portion33,portion34,portion35,portion36,portion37,portion38,portion39,
    portion40,portion41,portion42,portion43,portion44,portion45,portion46,portion47,
    portion48,portion49,portion50,portion51,portion52,portion53,portion54,portion55,
    portion56,portion57,portion58,portion59,portion60,portion61,portion62,portion63,
    portion64,portion65,portion66,portion67,portion68,portion69,portion70,portion71,
    portion72,portion73,portion74,portion75,portion76,portion77]

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R6
end FileSummit6

/- Summit7.lean -/
section FileSummit7
/- Vacancy triple [0,5,15]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R7
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,5,15]
def seed : Nat := 0xedcba9876043210
def holes : Nat := 0x8021
def depth : Nat := 7

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨4059,12185539787039954739,3267986976732187903,14359423021408343270,
  0x5c28091283c5227000300045280dc481f002fc6e00120002e00000e4622300239c23f1a800fe240584800115d000005e0e01c1409030bc04390a000762e1680000c7108e43e0e0b8c0303a0001018a64d88c005a0a0bc58006d8993c1a1600052285089c380d0f0802c1b0403866000b0680000518000068040400000118c83823000100034020001c00000003c000121c00141680000041505d48000b844261f128b434000780050271b0004e3d0a8000011400840000142600039098c04a1e0608800b60a80040131f0006c2016120460b318e84000060001819068240416163804200168882686000b876000022cd8000c9b82000150c00018008003e00120f0620d088105c0d5c1f06000328905012078280025198e5ec0b1e95426260e224542300098000d0000000586c00002f5088bc481f153e8003a5c0dc00111d8a02a780d97812000002970dc0006800321984038000834c0068000301ab5070dcd8000086806001705c56000700076281588c4e000406822940f8698c5f060e47e000009c402d00034003d150304425000f06c00130c474001487c0c00000ec00051588d261e09bd49af40401c4e0d58028003a3f0ac222b1a1ac6e0100000202f0c8ec00240b82000101680000001f0bc026900000763f15800422c1280130160701458705308c5206190a000370000056001d0015e9b4180456001d994983c0cab8000d068281633338a4cae01288858001205c0c00050000000000d404130988826391686000000004426031100870201184c2c3b1584800251b0005e00000fc022600001043a12841180b0a8980014000f00016792606c001c86c441400058481d190508a3800138301c0180000391706c40ba00028781b00000400a001544a2407800000e0001c0c08000e8421411010503b108c01a1d1287408081e8a46c00150d82426200183a27060a4060700084000909800162e00a142000000004436170c46a0400000741a002c89e32048203e09000f000341b0955c1a13a94002e0108c00111c0803a0e1f000182d000a010311000078370000000004c0b0209d178b80c3a01870222117a803a190a0000066068cc7e70422a530001b85c0a004590462000d0343a3817270502c2280000003b21000322c800700000090dc124d8a8007900000d82a220ec1018080816a05018e820001d0ac960d00b943000061d4102415800160800021062800001323f000001622000000832000d84600010b84810020387e0a000bc00352f87c06104a368001d130fc00301d8f41c00000bc023b188004c06000011226550340008068ac680e030284621138044206000bc840e088f0002c0000024131d8001218000003a0c1b8f42c190c8686e22140a5a63a1f8a0640000000003700000001705801e000060000005330303e3c110642400000702e36100fc7a8d1201d621b16000345c420000026578011c001b094000a000344a2a000b04200010e45e2e000204c391c29c003112000785c130003015150680033138dc3a3e1683826690b0cc0000160004a01100041a29582a81e3a190c836000c80000a3002b45425000f82c16480b05000000c054001c800001e388686e8c00000661f0b0c864380d8b8003702938560c10000cc1b0000140001c0f474022e8dc600000060045c150006a2d0f8287ca6750cc16000005c100f2d038000c1b8e03a3f1d8404c3229804421a0880076141282000000003c0000178f41013170602c3b22800162100060382e12800002605800025b070008a3f000007e00000380c0b0a8a85a28518e836160000116000b0e0002c530e80000100b452934f8a40036000004223000547aff478544c1e0018030220b10c00000001c5c09068011e001500000000006d96000006020361c01c082d0b001ec0018000343b04854400714850180e0f858160418aa5007f170001c351d0007e20060d074341305c1001002b4620b18010680000800060a0801400ba190b4d0b70000000a0188000c00150004800000b832001a0296007000004a1c040015600170000025000c81c8e010f4040f0a000742c5b00078020000000440003c3037740fc420005834500000001b002001185c10000e420a303058280c400144a3b0d0bc002d002107c860d088da00069d000034aab43a003b0004233158bc00701002c783e0000026860000020004303c7c0013024249b00010260f1c01824230011c4c18000002c091ea580019190c848040780076000a0500000068002400150c000190c9c41e350a84480000f86c00381b800809a05080001a2c89014181a83440000005c74001d9a000aa0001424251e29052095802c1c00160642024060f01a300a800402e00000007a4589000000100000161f0685000001ec760e1b0540c1a0a000328600214000014801a82c0e8586c2c11824020e15000483f28808003a130003c1e168dc9c4a0c8dc2600528e80028000187e3c0007858380e824601a0007c46300002000120e80036a31d801122e08850740011000b4366388c5400001442c000700028b40000000000200c6e41088000034598b04a0a030142c00000014e301c0a874000c090360f1b8003a0005000163f07000002f0001004001e0004216128001e8840898503a6b97c0000178ac1a00168000024098a846001c800ec2907a481600000607016230812c231c841ec2e1606870001e8a8001d000dc1a27358c40000070e01035498000e074d84c782a0f0000077010006c0072094000212000002e00000601b0e0a01c71000187c951c8047a121e8c80000168000019001a91e240e03c6e40188006c0025b003c0e1a09c00001d81c18000b034aa237f0c400b64c2dc62160433862001b0ec563e148484a2e001f008001684870000f8b40e00050006c003d07814000e8b83625000140a00190005c380c0500032000dc4c010f80050161b07800360000000321fa5c7e001686c3e021a0e43a08050340e3b0a8003c330a80050ff030a444000e0e840001d8d0001620801e82d158006836010059e10000e42e18000003e030000000111a0001c000980000a41d0d81e00000a88400190013c5c108e80a0e048a02a00090404e2c1b82c00331fa906e930c8142e29358001426030647c0b05800241f040006e09000c40008350d04200000910a050980122bb0986802007b0000e29149045c1c00290220f2f8f436071d834c616108e46c1b000b93800072006a00030305c00168006e9b0000134000018400040e084180e1a8401402168280020170850c00168a80000060b8249e360ec00150986c5610000b0760e1100026320008400a9158d40e19061e0002a000004c00190b4182d048544c22000240000168e40e7805000109e002883c171488000000188c6021000304a11110703232020f80007178a4101e0d800022c48800005f7fa6c4037000007a1c0d8fd4c320a0e8ee000480000050c0f80010170007c00028004426350007e2b0b06030115d8003200220002c34088ad30524b00036171f8341c34160b000000500002000dbd40029162c42e2612039266a070948e290620414000000000170f07800410000068000181800270084d0419000b400006c800002c002fc001f0900000001f0d4523a0408c5c0016a2442000a00076101104c103d048385c27150742803000081621000d81e35000e0280014848009d0f0280ae50000000080006000171d01000bb020003e00000302829178d916230e8d82a00000e47630000bc5438070dc0000000d410271482c141c15a780000000b400860082c629f3a0b02c43428e4e2000780000000c0087a001085800225d8ec202d05000403c0004d74121589522001f044540d0006c60330c80122b4138980001000f41800188007e271a801081f1184c7601021000000078ec0061458000607068c406150000068000faa86a12000007e1300088222600878420007800001900000480000080000e1c0c0101905078001f1d8a8d6b40c8542a001407856004f800243b000d00000000c8006d000980028008b47c05068001212148cc382a000008e001803c001a1c0b078ae1904c00150001412372301c460c00074742117060263d1305c1620000d404362c174000b131445a0d0f00058080008c2c00001a07035070b8ca001706898000000020261f80074a213845fa214a8ec009d090a018ac00040642e550882e00070303c3d12aa800130684078000084c7c7a000d0943e028002e1675001de000f0e928007e06c24000d0f87e040000800261c8a40a3c0001c5a3a000a450050000000000000000181f00000093507440c91d0001c04172b422000a0485a110aa4818001105c661a1f9e4600008b785a111da310411528d8000900000003f0b83800070002400122b0941a2b002fc0c160000002fa00004243a168ec008c0a8485020168841c130ba2c00171b0002e000681c0000000a4003b0e86c1e0012800006f0725ca01f6412978120003068001705888001a0847e1a140e86a001d81c1e00078ac120f00044020012ad000230c9e512000c9b9404d5904c6c150005c002c488015c2c0005040281f8f0720015aac0a1a0d8982200002401c29188945a29180005e00000ec26220a8486c0e1d8000e00000c800091a0dc4c001cae400205a22400000f07d7adc0000c1a3d1680060001c000000a3b08006001e8b800bd1a804103400000000c4788c0000001341c2c02034a800000000038048700c00068bc30001d8443612118004c0e420740e27138880000000007800030e56601110ec1834110000006058005a2400024b2660c0005a38158904e3818b6074811306c007d1e00026260006c06270c0c45a18040740831000382c3b580980000160b00623058d9240000110183114890003d090e43c05060982a8e06898301b0e8d400004801826251b04980004ba6856a51a045100a000e40079133b400f30004d10611f828003d0e89860360f1fd941a0003454160c8001807020246e1006088503d41000001d000244c00000006c041f078f60000035681d4500158001b08864335e8cc0c91033097e004a0c03a0000000001f188000007078501a3115a2464240b0005e301482c00000000044181d8683a050008c5e2d06088629406a0400001ba046000010786c0a19024002321000000c2a0d80e250a834001417a486a00038100081000e80031161746615028002039168586200000a8461b00030720000064001f00000542c1e8d06020120345c29008001800051dc001a001d848290200000001e0b02c0a1e0a0e036170fc000014800162605014542a068000a0d010e46a090005c042e100a062622d8000000000ec001d000000032018743c001f0b85a2d002785826000b800201a80800381b0ec7631110001a14180c4400b1c801882e180040040000843e31010003e0007a7c2c09000901401000c41ca2062743e3a0103908000c05c2200190480000058a800004223034000091c720c1b8004c0816884000050000122a0008400230581c0c0f000000030000b476000382026120f0b8000609ac80a0015000081d00000462e148f184001d8157800000005000140000664132c000490d80000721aaa45434170e0522b000b83c10069402a012482800141206c4200400985a39000b8140e1a01c54000f0000e060c8001600050d400061fa90002200000702d000c07e000a05c3215000701200070d85c00000741a151100030100a8102c961d0d00000078582c000000c14005485c7000000cc4c00000e444000004c588b1687c1e1f4b0186e9a1f0d4529e1700016000da7c5c00000015629018b02c2700074000000800006b00000001c5688838340880000263e8001e1c150e80034018b81405000007a01473987829170e030001608124001f800004f000b000000002c4e1f000c01c00178044808178d836004a07000000b0f818050d138483b00001120e4880800005f8001a0a16840462b058a926060100000350206c0000088008c4f0f0b18e0000070708f1b800001e1d8000023140004ebc000280000008007216209f400294ba84d22b388c85c4a00069e02a000f81c00118a550ac000280035001d1283405800520000000482a190002e2b0b804000d1500c70000d0e868000003802365d0b8940c118007c0d118984a1d008f804001002824000027400a2008b42800108000c1a0000800140b800002c06001680c00001020b000006a32128817c2d1c80046001b1141800000d47a370d860007502825f61c6580000100b08c1a040a06c0034000cc5029000fd1200008e4581b1b80076001a800003f16830ca001d83dfe3e110240000150dc32010000072b91f0b40000060e4640012800000000000004d,
  0xd1c42c1d8a400101a03c581a12068320001870007a010c8143418068761c04178c0190306c0a3a5e890002a120911e0a0002c000018000001f0480042000009c00111987040b11b8b47ca70000040110007000331d814002f000807207000741c2305800005b400000e231b00002bc000b000b70006812000002068001b8e038060500000003c85cc825070009431001a000360908c2a001c87476100007c04050e8ec00b500034b238170002a270d0b00022118002017000a0002a1db211e2c000308a1a000d57874000541c000007838320d83000371401cc205118180c000019d203a1609400bd058b10800000ec00311b001141c0483000000f03800930f0440c001a2943a000f8006c9400068001f00024681b1e008741e0c0004209098115c160509070d0022f810000da252a2f080810c1a1d0005a351c845b42706000761200008001a4f0005e00028605e34000d85a241c8000034150082c00180003c365487000021bb546427000001eba598003400469b47401188bc0836000cc1c006baf0000000048003c3e0005e0e068905000000fc523f021f4000d148cc001600070042d00000106a1c8601e43080fc1a084b80000550000036001c0e000051f1c46c2854000767e0f0b4360a0986c60001601c003316000460700264460f1603828071283c6a3a08000243b040b41c0015214c8001800052000021c4a360a800000a00074280000000000c00034762d09000c600000001e26048003c00000ecec03170f44e000e8005630000e83200000005e22748003e300b9f956911f8fc762c0e8ac48001b0a0004f550ac4a330c04c001b0603c4800028001a32150301c3614094001e000e0187a00019b0000f0dc686d0007c0c290006800092d851ba29000dc002d1d000000b000003a200a2c0004b188750c1f00068661d750746e004105c562c0003000001d06c0c000da844e0004048001b000f8602100044aa330908c00320480046f80c8fc7e006d8c81c10050dc0e00070386c70170584800068a0000d4c80000405b00000a3068204000110ac04150e0b4ac0613800301600014700935be4360c3c0000000000e81c1a058484c0403800200d020004200010c8001700000041e0685814001e80016000904800000880012091580002170f0f04a001c2a8003900030141800050ee001daa01a1a0b03800002400028250007400c5118517c9b002780015070000014598e454001e80000190003cc03d000c8221605888260012a541e00040b8ee39000ac182c000e07c3b2e068002e1b1ac0000198485c130504802190982d427b04058000b0d8c124000629c1029110d860553583cdc09001f0320002840763600000003b000a91600000f83811470c43600000d822a20f0003a59038000600140000c36020500eb1168c000005f0005c3c0887400001f000543b5e1e85225190905e000e8e4543f0c06118370002000651f00034240008c000e1e800001a000c00009180546e00031b87455000d8000050000002d1d0580011000a0221f0008c7c00000a000f8188b01c000c8005a3a138cc6e3200000001d1d2d46c00141844e0600044981f00000321f1c838485d1a078621a000441a060c068000f000002200160c00000550c40029048940013028005c28070e8000716948002b02838000b000004c00000f46c0d000000a00120a00e35100000083000fc32320000c001a00029a63b0000026791205c4a00000247c001e8e01e001716164b2168e800d61302c6c0b358f4582607a300000098e04a12528145a0a001242a340000448000218400354b0b05611130000006000fc001a1680000000b0cc5a000006000012a0b43e007f150141d0204800001a80000930002c48331090400000008c3e3123070183c0004c0003008b8002147824583d000007e2a1b0c844a21c8544c00000e800a2000942a001b0004803070ec1a000e81000000b87936004e00000cc398007200018f80000000f00e3f1b0145693188004a241e8b000000eadc122d5e8e862221e8c43c350002c260003001020c07000001d1709430000489436001302c24a71d17c323e65004661e0f000080e15000601d11800002d000f82c00120ec623405a64003a208184424180c0481d168059e3101808840c5c0554e00000241a160f000703b078e97c1d5f8381a25000b82e160009d1c140f04c44110206c08140007c567b1d94c0000070a8001c000f4001f198043c16180956a100506c24000580064000006c420d001245c3f0e0346600198f4001a0005d16240004c001a088002e2f4a8d074011980050870aaf4000014801721000000001e12af48e00002a000002f8887a10000000000190940021198dc000d0900000000c0007c37000d81a8270ac0003d100004e00010a000000005c003500020500e170ec2c0c000445a001f00000000b08072001789812000b87000dc338007619080c80063000004a150d804bc1a1d8646a001b00050095580002360b0e846000b0ad4c1c098dc20350008800281b9f0001a0f04000000f8c4dc0005045042e0b05026a50004456280000026000d2f400090024518065d0b44a3f1380000001f1d01c130b24c76000303c0c197c81400ac000d800001e80030201e0e86400018001a1f258cc501a48854061159824644a598a8460d0e82000001d028541303218302e0b104000c55098005f0e8dc000013810000000078001e00000407c7200000000f8740035168016236160000200008ed603c0808d5c000080070340f8000000090005a003b0886c1b170705622178482e0043018403c31000000012094080311000001a0d0000000000d41c00000404036090b400230506066001b190000800028001a5e8d82c003d131842e140cc2e00001c06a27088b89e85000f800fd0a0e42c0d451d0123c0f04c008e050bc6a00100017806000f85c0f0681828084b8006c1f2c00060190c8fc000c668540a221d8e40024098f86000088003e280001000300785c563312800000019898481700398360c1ca8000001f0992c00000d05a1c000280028160d9f23a198007019000000e001f8a0000004a0864ea190000000193e06800048002a15188616036000682cc30009c000a1782c240052800002a0e80002200c8a000ba150cc50050000000960c8b80ebc000002830000807e000a048003f1c800760d00000523f0000054281b85c3e0a4c0a80021528004e3100000482f000000c854202c001b38880002b1e0000000178841a02000113a284e248020c0002c441a000000449528946e154f000000006880001b000b4002e0b050520c0018d22000d81844033880c2c00168587208148dc7820000b0660a019e0765b1ca4458231f000240a000583a39000b8000c000000016158000813008a06c2505000002762000007a1a9c400110d0004c39000545a00010fc029c148d478090005c3800068645a17198ec206f0c0c8c8007a000261e1a800441d00074100015800003c0b04840000e000420812b503e0200208522c0000000001701400181c85c0038050ec000000030003c1d28008002700400304800000330e0b154181206022001d8d80000170e000001901d5a78138d81abd090e87c25038780000000c430001a0645c19000143c150f27c163c0b91c2e00001246c20000f85a00000002c301b02870000d0941aad000e456390103800c10000838b3080d81a00180000a000601c000010000000061808180e0b8006e2f1728400181a8996205000614800000c0721b000d8121d0d0c0003b088c9041f128000000190b47400000004400000346000003d45a120c0000e411f0402a004a8f46000000340000000bc00190e80c0002138000000368002200150b86e0f0b0c8f6001d8004e171796c7400170e04a000001c004c0b820020000228180012800440500000000a001ec1800000405400000000000001280600190c074181282848221d888103c0a8000e000a8b80c00000b5301117368000a05830281914000002b088f00000058017828028786225000107234000b40009000381c201580004904080000371b23c003b0392c002f168001ea3170013800110003e16120005a210000068000002c22304d8b0e8295d00026ed1e8a00a000a83000361000152821c8007600000e0763a000a0000e000844c1b0d8d19427078b862350e841680c1a82c7a000005cb21a150d408220007c34120cba800800007822000002c141e1600000260b8a4009a000007c76020ac3407000005c330f09cf6000603c3a00000013c000000016441985462221b800000000000be11000dc7a361e03876891287000000306400b7020941600000380031108000e00070c4003f3f86c0ca1158000000060b8702c15868001f190cc442e3383d022816884782a330fc001118890000000060360b1b00000a610800000000000126d0908400000c0006630000ec423657848122f1c801547f0d8e00023130d836001600048000000000640a88132001a824000018874743e100003ce611800762e1d8a46a0100005ee0a0004800002405c4413000acfe000106000280f09000220584c00204b044363c0009864000d07c5c0007af800340000042f0000ec7e00068404000498000025070001038000003a002e888183f000011a00000fc6cba660641e3900000340b1d2101e061180000000000c1ed20d0006e0000000007f1c8015e000619408291b8d4daef1112876180026c00130530808350b00428001b09c60000a830986a16800003b1e80000261d8845a0012019287e090000c000d0806c11000d92e001905c10000b8a46e03148005807168b000001b0140e00000200005000bc00b30006c3801002f00213000b800360a8345027000cc000016aa83a00140dc44121c0441c1c1bae4002d000755400030e5fa00138d07cb600034221d00074040c0b04c00751f084002e0f800dc00000cc0000530000228000006e000e04460000981c420b000012c2e1b0f0f8000008c240d000741600158741c2a0181800000f8e00a3305000000017800c4391182418061a0900e2f0b8486870180186a000683c46000002c00000007c00000003418001b868002c108e400203da58000b00084b00c00000001c000b800115b8a0642e118004088000a08e2d1787ce62303000700301a940000018b40000000b8440b1d800001c628006800068f04800138000025000c016000000018301a8841282378f01c335f0d99e3d0101400620200000002f87c0c2a1b86400ff000005e360e0540800170bc003300294620d48a48000b06800006a160901c3f1a81866000005800000c00016301f23c5c3a1487c00241733c3c00148101ca818044100f0087ce8650f0d800320004c0035198e40819078005ad70008000000001424001f0ec5421000ec4a144c1807297018484e32150984a251303c1e0605000181c07038700e0e8a8dc00149c01a1b1e8f800000e0000029118003c06160006a001c800481a0a828002a0004c0017008401806502d0000815ab4282c0d000280c1905400050000000000589c0030508003c0003868682e360003c0d00084001d090a04a731b0b422004a0c4be28000000011098b41a2e180a0040e080fc68001b000062e068141c2b1a8009e37170b0c40019978542c0c0002a101900400960d8583e0f15078001a000744a0e0c8005e00109481c1e1e0001a0f1d2a4662d1806c327d2d130361c04aed0032002a86821170000006550fc260c000f40000388002a004c0f0765114000002d768006800480403466000e82e041e0b45035000745e000b00000001983c1c191087c00001b83c121414028222b0000000054b0005a2900000143100000c4000504400000f8d07c00000e93e2b0f0242ec7000000086070743201158ec000047000002b0007046042c828228900028f4850001c341f1f0004a0f00021b4001e0dc3ebe148c846000000000001e8980c00080000204002247600000000c210405c6a000384c007e040d40028178cd5077118003e3d001483ef23b878000872061603317821021d140ccca000486800390a0005c350006c78160307862000c8084c091f88d0428178084c33000e800274c0600000000d87600001e01c98000819a3a160cd5c1a190f17a0006061142c0e818001d0d0400403020c0742d00000382905800000c0001c4c17268b4002500048000f1e96c1aa003034003e000f4121c0017400005088c3e2d12880000c0f04066000280032941c0740021000602427000780011020247c35000a8000607984682d0b8b400380b00000310200056f50001c7e000c838bc2d130dc0089000006c0000000180003aa4443b002ac0c00000c41a2d170040000000f1be15,
  0xd85200000000000560a40000000b000011002804294706ccc036f3ec6600000bc1a0113070602b0d07c0cdf032007831002a06200000000c002e8a40c001800050120c000142d0b88852ce033fc16010009c3a363d2a05e3d0f8004e280038000004985c421b038887206000f83400558a4662b1301c6e00000003200058157624000d800000009000000d8005c35138007c1a000007e911d8900000728006e2e00000fa210005806000006418001c8ec4200000dc3061020843432000007000000ac009f1e06434000022032300380008001d0fd480713adc0017000300000000743c2200068768b170dc063d0f0d85a1f1c0ac00161f0347600170a84420158f40000430900a05448d01208002944400001206c29000a00000150700003000a112290000076790ca807c35000d9343d1914476060603800a80c014120a0009c7c004d8000020138401816258e8761b000015a3a07028442d44a1462bf048007e00000a87e00170fc3e4a578b068001d8004000188b036370603c50040007c721b040919e0b002981a3d2c0e81e100a0383c05060011e005a894382e0d800003810a1000210e8e400000202c003a000dd7c5a0004c3e0e020684073000000004458001c1e0d0f97c2d000d80087198c8701a088443e751709c1e363680056000a800001b1d0001200588b400004f00192000b8086c000f0ac623b0080018001880000000001c5e36420a4123d0d09c362c5701c3827000cc482b0f0bc22330096c4e0000020321a1d00000000f184ea68040e820001097000001e8980007698000005088641c06668ecf22f130e44a001302818390a0146c22000684e351e8846a001d8ec3e2c3a801286c4807800001686c0000000c8460016870040d3a24c7206000d03e0d1b09040290003000141f8383621128a46a00130005ec13e9c4683a518007a1c000e800002e0701a384297c5a4a000003a00010844c851c0553a00180b150001f8400039000146c060903400e4139f43400260204a2a000acb09d050005c1b1d0d000000002c586c110e800310001c561c0003c70371a8540a3b000345e0a000b43c0b130ec58075b09c000000010002a6487008000004808300009c00011c0005c0000060002d00000c427010c80004000001a93170006006028005814008bc00211eae40011190f884270000c002d170e85e00000017e1d1a0001407003dc00241e8c0001e020ac00090004454000000800240b0000025410cc301d119d42e4e001541600000b00404001ec7801088000019108003c220583c0e14000007e2e000f4841f14000521b0f81452071d06448000d00046000e0381c36102908c2902a742c0a0707c1400140ec00001d8001e30048001c3e0f80000023a8000000000443800080c82c01150a02c08110f12e0063004c21b068a80000000882e1b00004002d190941a00070686a00238a80000003fc0edc17800faa000000540000000002b058005600000986e3b2785c003e0005c682c0005dfc00598b858000f824123b000542200000c87a8a1603012001a0740021002f8002d2d0803e171b8880000580dc44000780000005e8003c2100088000e148001e3f19034121f000a03c2d028c4000014078002e12060002a1d02824101c8ec020d1d064720001008001d10001320d0007c363a3e870643a128002c00000700018078f8441e1a0243ad10012c6e0f000006c001b878000000800620000258e4001a000363900084603f030a47423000380c0516044de000d0a446011b0882a00100f000000d8ec180900028382d1383854af00010083e028a402341b000520c1a8bc182b002081a2a400517c1906074241b0a89400280000000231703c38a1060b0000c148a42e280b830003d0a960003a088005200270cc00380009476320a0783a051311c46d500070520c09800000009858644700088342a09800003c7c0056e05000a458201306868e00009024000004000001b09c020000008009a1a0a4661e0009c000c0009c120e000a4080004014740044800769b1f8000000000a4781c030f800260d00c320802800d4e01394000051f00c0020000e850ed0d80000211004c00001c8d072231485400001780040001e0005a27028013a3c538fc000e000a462d519800020e0007018720080000290002406061a0002a9a000dc380d1a000002e078003c25000a400281d8000000000006a000000c103200221021a1400000390f89516b01b8043e0b0002c520806800682d1f0945038450d410130000046321e0680037000002a001a93400a8000c058101409040001680000570d800002810880420000000340005864002a001e52000000002c100000c6c271180072260a8384225088083e00000601000070c440121a874721e4f06000010a0003aa3000000000098dc0000128002c27000d050d900000002e0f01400be000242800000005a08190003436000600000120c804160283800070005460391c858f02a1d0d87ca30013c7a6b1a08874000d820501f148a0002a100342c00170f85600000f0023b038011000108000019128947000000b82e0015000003a00000322f0c1bc34311482c00fb2d8685e04091ec00a200099f202000e06e2b05000121c1286c00001a8bc382c000000026198544c19188004800031b44000000000016050003800780001c1b148007e0000000002f0b1182a001e2900009110dc3c3d000b0761d14000741c178e40000151506408000fc203007228001e1f08010150205400941609800131d800301a1b88c18001f0a87c281a0680c1d0304c0000188b45a192f8882800000002abc00008001c190a06000000b87a2e178004c290c8101c000e860123e000b0763029a6d2c3e0029800351c048660a140b538be000b8a8000b8001a271e8580a0d0005c00340f000009b000cc440a000001a13000b44c000000046004382864210d8a80000000d82c000c0ac242300054743e0b8000066140005a181b0a80c330000006000001800001007c6800110b028cd3b000002c138c850000d020003b0005870071b8006e0019000681502024f400170000005090383600210007c33150b85c3d071fc7c36000f08c07148e87a000f01c4a2f0000000911f854721114098e8000d8d80000478006600160000033022c86e7f111d4521710098001b0886c001a000ac003414000341d0c00022001880000000d060001700000000d18849102c108786800538000a10120041800000905c005e0000000060f434b8000007a0a000343a1b0019400000000000003d0d80015490cc7e38100007043000540623072657e00171c8064c198fc0439130340031000480012130000035162812c23000b8502e1f880720d0000066231aa400000170ec5200000a44434178b56e000003434001e8001800258d4643a19044383d0b9fc742d000019e0b0003800002208800001d8c418260009c52002b24c32001b0c07c0006000002c4180126201b088008d0da742800558c80000018e800170c8a800001f88046080031400150f8003a000a02c08b61d81800530c87c60060c0bc0000060004c26000bc009609190341800000000e468a8603a118002200128f462000004c20001703c2e001f0f000370001004331d84d00000f2d05806000017821460ec4631448004694010dc660a130000000070e44c090e0581c391823034240299c002c1e0015000040bc6a00000b000111884c2a001b8b8142c000e47e101d8b59426000a014640008874000d0f4003b1e86800002c00c00334c2c4f6061700878de0004c001b04008440000124a0291a0185c031725c4600158546004050005c26070ac720a49838006b1e800129212878001e1506c3a9f11000201a1d0000030000ac2a00000007a00030b876000d8204c05088f480370022438000a0007c250000026001b8001c03000000a13030980c0506048008913800246b0013800004a0000000040502e0000068542e2692c00001324950000985466350003000021f9bc002d0000076781e864000800078182116801283400270002412800001005a0c0c00000240037180480012130003c372f800421d000000017000b0604c0187c00001b00000191b0e0200006810661e1280c0010039d02c0202204d027060dc082e198e42462000a1680a02a38464b000e8720005830261f00044261d00000501d0285800006809c362e1f8580000000000000000006a361507c34001a0442c00000b5be000105c002b3d0c000001b8003aa000064002c168001c3811800006d0e8340e2e110e05a3500220002c1d8a834861680040431987c00e31b098001f148600009010012c370c069a2741e800641b0700122003380054320383428121b8406a020000014000000044000006c7836508005c2505a5c6c20000005200138cc003b1e858000a1bad4a41d1700000204d0704600150201e61000c87a000000000000800000001c1d4680c001240035000005a2f040a848391904400e0000945c000800070281f0e96807012e0e6231e0000038002c442291c8ac282e0006402143a0004a004ca28503e000c81c00010a01200140ac3aab120004a150018800001b8003a3c0d800220000064303f10a0c4c001d83812330000c2c000000c3800018181c24000005013118007429170080e2600001523d0008c00671a0906400099680000158d0003d0000c32000004c4c7524a983000000cc00030f00002001f8005a2c498b410001d0b0581f370007a0a11000000012000023c050000003168f412001100156001682920311a22c000b00000002c130386c210c80006000f88000ac1b8586e0000000000000094789f028340425000a4001602a105e1e000045c33000a800db000b9a20d140487606040c1380e148005e00000002e6c110f8223e670c0583b002286e001400000e50c05872000003028360f8486c3501050441b170007e00002ec000007821561d000001c390f82800561d8d4422b0500014001d8f44c3900001bc3b3f038b6241a8005a005d058340d000502416060152a23090d05400078003416002bc20b1000b0003304068001d00000420c00000003b1a8ac540d540ec22002a0006c000000118211b880ea1a0009400270d0013e1500000162e090002806199185c2a1d0c000320000c000a4986c0020188e4440d050645e040006c3200000000011180805a22168dc0a210e800001e0003054000c8307a2e028a80c000000048000006850740f8e43c001c9604a9f1ba58002e1380000651700c00031a001429b000e5f03501800320f1380048231c834000a000000092568d9a000128040c14068004a0307010001b000000024000e83614000843e00070002200098c85e3d000ac0000100f81227142182c000000000620000c5a014c80034000d8a80029000900000000413e004900104191da885e1a020000000090883e1d36820001f460004c21000005c00000002600000f06c36160640011038983a000900126395b8002c00000003a8e000003c0012ae408001718c3600048004400190a40017020e83c130600018881900020390b8d800001f8b400291583c3200000008a000d84440001a8d0063a0d85000230d0a400330b8000021000f800136e80048001c0008c000000000cb001282aa70d8b8001d000f404ae00000001603800280013800002e0c8e85a2e170680002011145c0071004b60003020d46c000011a00000000000588013e38000282eb047800003d0d01c2e08170001e0e1d0643e301602854090586526155f888663600800a6005a0642e260d001ce1b0b23cba000000000001c8246c03450a0003d000b4de274f8e04e1e000647e06018601800048b076377d07840000028c10212600074205180036290c8003600150003c11058aca400020001a25000c4f4001f0d81eeb0026c321000000000c0e02c288b428a010381f83c7400030ac00006207c00000caa00a185d9fc6a001d0a000000f08400d9098004e010004816290b860f4340000000000f800003b000ccf03d1c8257e2a020e0b80e19a74003f1200012001c80872530003448000c8001a000b09000000c0bc000d040000000002e800200d0004c001580800000006464005d0000000068011e00000bc1400000e06c00020c000b70000104280003c00b00007c2400000c03c000000800440f860288d07078001e1800000240189444081984c14b2258ac16000000042007697c1e0b728a4763109000ca306c8002c000008400081a84836584a868362e600ec602e118f4a43a000006a007e8b41c33060d854331385c0000000a4401f080ec000f0000000ed110a82c161a018460c118004c30190140000038006a3119050561604800e085080682a03,
  [
    [(unpack 7 0x95a9eade9da9ea,[.ray 10 13]), (unpack 7 0x95d9edae9ad9ed,[])],
    [(unpack 7 0x95bfabd9edfeea,[.ray 10 11]), (unpack 7 0x95d9edaebaeffb,[])],
    [(unpack 7 0x6576b7abbfeafe,[.ray 10 14]), (unpack 7 0x6576b7efaefbba,[])],
    [(unpack 7 0x408495c889dcc8,[.ray 12 13]), (unpack 7 0x408495d998cdd9,[])],
    [(unpack 7 0x9589c8dc9d89c8,[.ray 8 12]), (unpack 7 0x95d9cd8c98d9cd,[])],
    [(unpack 7 0x408495c889dc9d,[.ray 12 13]), (unpack 7 0x408495d998cd8c,[])],
    [(unpack 7 0x408495c8894804,[.short [6,5,0,3]]), (unpack 7 0x95efdecdd9edfe,[])],
    [(unpack 7 0x6576b7ab6a76b7,[.ray 7 10]), (unpack 7 0x65a6ba7b67a6ba,[])],
    [(unpack 7 0x1065519556a995,[.ray 9 10]), (unpack 7 0x106551a6659aa6,[])],
    [(unpack 7 0x1021629556a995,[.ray 9 10]), (unpack 7 0x102162a6659aa6,[])],
    [(unpack 7 0x4065549556a995,[.ray 9 10]), (unpack 7 0x406554a6659aa6,[])],
    [(unpack 7 0x1095516559a665,[.ray 6 10]), (unpack 7 0x109551a96a95a9,[])],
    [(unpack 7 0x4095546559a665,[.ray 6 10]), (unpack 7 0x409554a96a95a9,[])],
    [(unpack 7 0x4065849859a665,[.ray 6 10]), (unpack 7 0x408498a96a95a9,[])],
    [(unpack 7 0x1095516559a69a,[.ray 6 10]), (unpack 7 0x109551a96a9556,[])],
    [(unpack 7 0x4095546559a69a,[.ray 6 10]), (unpack 7 0x409554a96a9556,[])],
    [(unpack 7 0x4065849859a69a,[.ray 6 10]), (unpack 7 0x408498a96a9556,[])],
    [(unpack 7 0x10455195a96a56,[.model [13] [] false 6]), (unpack 7 0x1095a96a564551,[])],
    [(unpack 7 0x15405495a96a56,[.model [13] [] true 4]), (unpack 7 0x4095a96a561554,[])],
    [(unpack 7 0x10455165a69a59,[.model [13] [] true 10]), (unpack 7 0x1065a69a594551,[])],
    [(unpack 7 0x15405465a69a59,[.model [13] [] false 0]), (unpack 7 0x4065a69a591554,[])],
    [(unpack 7 0x1065519556a96a,[.ray 9 10]), (unpack 7 0x106551a6659a59,[])],
    [(unpack 7 0x1021629556a96a,[.ray 9 10]), (unpack 7 0x102162a6659a59,[])],
    [(unpack 7 0x4065549556a96a,[.ray 9 10]), (unpack 7 0x406554a6659a59,[])],
    [(unpack 7 0x10455184459884,[.ray 8 9]), (unpack 7 0x10455195548995,[])],
    [(unpack 7 0x10955145598498,[.ray 4 8]), (unpack 7 0x10955189489554,[])],
    [(unpack 7 0x45844054489554,[.ray 4 9]), (unpack 7 0x45844098598498,[])],
    [(unpack 7 0x15214062569554,[.model [13] [] false 8]), (unpack 7 0x40955415216256,[])],
    [(unpack 7 0x40652612519554,[.model [13] [] true 4]), (unpack 7 0x40955465261251,[])],
    [(unpack 7 0x10955145041051,[.ray 1 4]), (unpack 7 0x40955415014054,[])],
    [(unpack 7 0x10655195561501,[.model [12] [] false 6,.short [6,5,0,3],.short [6,5,0,3]]), (unpack 7 0x40655495564504,[.short [6,5,0,3],.short [6,5,0,3]]), (unpack 7 0x65bfab9aa6bafb,[.model [13] [false,true,false,true] false 11]), (unpack 7 0x65efae9aa6eafe,[])],
    [(unpack 7 0x15405495514559,[.ray 1 9]), (unpack 7 0x40955415594551,[])],
    [(unpack 7 0x10955145598445,[.ray 4 8]), (unpack 7 0x10955189489589,[])],
    [(unpack 7 0x45844054489589,[.ray 4 9]), (unpack 7 0x45844098598445,[])],
    [(unpack 7 0x10455195541559,[.ray 4 9]), (unpack 7 0x10955145591554,[])],
    [(unpack 7 0x10458498596551,[.model [13] [true,false,true,false,true,false,true] false 8]), (unpack 7 0x10655145849859,[])],
    [(unpack 7 0x10955165591501,[.model [12] [] true 10,.short [6,5,0,3],.short [6,5,0,3]]), (unpack 7 0x40955465594504,[.short [6,5,0,3],.short [6,5,0,3]]), (unpack 7 0x95bfab6aa9bafb,[.model [13] [false,true,false,true] true 5]), (unpack 7 0x95efae6aa9eafe,[])],
    [(unpack 7 0x40655495564559,[.ray 6 9]), (unpack 7 0x40955465594556,[])],
    [(unpack 7 0x10655195561559,[.ray 6 9]), (unpack 7 0x10955165591556,[])],
    [(unpack 7 0x10655195894854,[.model [13] [true,false,true,false,true,false,true] false 4]), (unpack 7 0x10958948546551,[])],
    [(unpack 7 0x10955189480410,[.ray 1 9]), (unpack 7 0x95894854154054,[])],
    [(unpack 7 0x10955189480445,[.ray 1 9]), (unpack 7 0x95894854154001,[])],
    [(unpack 7 0x10455184459859,[.ray 8 9]), (unpack 7 0x10455195548948,[])],
    [(unpack 7 0x10213265267332,[.ray 3 7]), (unpack 7 0x10216576376276,[])],
    [(unpack 7 0x65263273672632,[.ray 2 3]), (unpack 7 0x65763723627637,[])],
    [(unpack 7 0x10213265267367,[.ray 3 7]), (unpack 7 0x10216576376223,[])],
    [(unpack 7 0x10655145041051,[.ray 1 4]), (unpack 7 0x40655415014054,[])],
    [(unpack 7 0x15211051126551,[.ray 1 6]), (unpack 7 0x15211062215662,[])],
    [(unpack 7 0x40652612546551,[.ray 1 2]), (unpack 7 0x40655415215662,[])],
    [(unpack 7 0x15214054156221,[.ray 2 6]), (unpack 7 0x15405465265165,[])],
    [(unpack 7 0x15405465514556,[.ray 1 6]), (unpack 7 0x40655415564551,[])],
    [(unpack 7 0x40652612546526,[.ray 1 2]), (unpack 7 0x40655415215615,[])],
    [(unpack 7 0x15211051126526,[.ray 1 6]), (unpack 7 0x15211062215615,[])],
    [(unpack 7 0x40652612015440,[.ray 4 6]), (unpack 7 0x65261251104551,[])],
    [(unpack 7 0x15214054156256,[.ray 2 6]), (unpack 7 0x15405465265112,[])],
    [(unpack 7 0x40652612015415,[.ray 4 6]), (unpack 7 0x65261251104504,[])],
    [(unpack 7 0x10213265261201,[.short [6,5,0,3]]), (unpack 7 0x65bf7b3776b7fb,[])],
    [(unpack 7 0x10455165541556,[.ray 4 6]), (unpack 7 0x10655145561554,[])],
    [(unpack 7 0x6576b7abbfeaab,[.ray 10 14]), (unpack 7 0x6576b7efaefbef,[])],
    [(unpack 7 0x95bfabd9edfebf,[.ray 10 11]), (unpack 7 0x95d9edaebaefae,[])],
    [(unpack 7 0x95bfabd99aedd9,[.ray 13 14]), (unpack 7 0x95bfabeaa9deea,[])],
    [(unpack 7 0x65a6bfeaab6a56,[.model [11] [false,true,false,true] true 0]), (unpack 7 0x95a9bfeaab9a59,[])],
    [(unpack 7 0x95bfabd99aedae,[.ray 13 14]), (unpack 7 0x95bfabeaa9de9d,[])],
    [(unpack 7 0x95a96a76bfabb7,[.ray 6 7]), (unpack 7 0x95a9bf7b67baa6,[])],
    [(unpack 7 0x406554955645bf,[.short [11,0,0,3]]), (unpack 7 0x4065bfab9aa6ba,[])],
    [(unpack 7 0x106551955615bf,[.short [11,0,0,3]]), (unpack 7 0x1065bfab9aa6ba,[])],
    [(unpack 7 0x409554655945bf,[.short [11,0,0,3]]), (unpack 7 0x4095bfab6aa9ba,[])],
    [(unpack 7 0x109551655915bf,[.short [11,0,0,3]]), (unpack 7 0x1095bfab6aa9ba,[])],
    [(unpack 7 0x102132652612bf,[.short [11,0,0,3]]), (unpack 7 0x1065bf7b3776b7,[])],
    [(unpack 7 0xbf7b67266576b7,[.model [13] [false,true,false,true,false,true] false 0]), (unpack 7 0xbfab6a2665a6ba,[])],
    [(unpack 7 0xbf7b67a6ba7b67,[.ray 6 7]), (unpack 7 0xbfab6a76b7ab6a,[])],
    [(unpack 7 0x95a96a76bfab6a,[.ray 6 7]), (unpack 7 0x95a9bf7b67ba7b,[])],
    [(unpack 7 0x95a9bf7b675695,[.ray 9 10]), (unpack 7 0xbf7b67a6659aa6,[])],
    [(unpack 7 0x95a9bf7b67566a,[.ray 9 10]), (unpack 7 0xbf7b67a6659a59,[])],
    [(unpack 7 0x652632bf7b6773,[.ray 2 3]), (unpack 7 0x65bf7b37237662,[])],
    [(unpack 7 0x1021326526bf7b,[.short [10,0,1,6]]), (unpack 7 0x102165bf7b3776,[])],
    [(unpack 7 0x652632bf7b6726,[.ray 2 3]), (unpack 7 0x65bf7b37237637,[])],
    [(unpack 7 0x106551bf7b3723,[.short [12,0,9,7]]), (unpack 7 0x10bf7b37236221,[])],
    [(unpack 7 0x40bf7b37231201,[.short [12,11,9,7]]), (unpack 7 0x45bf7b37231251,[])],
    [(unpack 7 0x1521bf7b675662,[.ray 1 2]), (unpack 7 0xbf7b6726126551,[])],
    [(unpack 7 0x154001bf7b6756,[.short [12,0,9,7]]), (unpack 7 0x15bf7b67564551,[])],
    [(unpack 7 0x1521bf7b675615,[.ray 1 2]), (unpack 7 0xbf7b6726126526,[])],
    [(unpack 7 0x40bf7b67261201,[.short [12,11,9,7]]), (unpack 7 0x45bf7b67261251,[])],
    [(unpack 7 0x104504bf7b6756,[.short [12,0,9,7]]), (unpack 7 0x45bf7b67561554,[])],
    [(unpack 7 0x1065519556bfab,[.short [10,1,0,6]]), (unpack 7 0x106551bfab9aa6,[])],
    [(unpack 7 0x1021629556bfab,[.short [10,2,7,1]]), (unpack 7 0x102162bfab9aa6,[])],
    [(unpack 7 0x4065549556bfab,[.short [10,1,0,6]]), (unpack 7 0x406554bfab9aa6,[])],
    [(unpack 7 0x1095516559bfab,[.short [10,1,0,6]]), (unpack 7 0x109551bfab6aa9,[])],
    [(unpack 7 0x4095546559bfab,[.short [10,1,0,6]]), (unpack 7 0x409554bfab6aa9,[])],
    [(unpack 7 0x4065849859bfab,[.short [10,2,7,1]]), (unpack 7 0x408498bfab6aa9,[])],
    [(unpack 7 0x1521bfab6a5662,[.ray 1 2]), (unpack 7 0xbfab6a26126551,[])],
    [(unpack 7 0x154001bfab6a56,[.short [12,0,9,7]]), (unpack 7 0x15bfab6a564551,[])],
    [(unpack 7 0x1521bfab6a5615,[.ray 1 2]), (unpack 7 0xbfab6a26126526,[])],
    [(unpack 7 0x40bfab6a261201,[.short [12,11,9,7]]), (unpack 7 0x45bfab6a261251,[])],
    [(unpack 7 0x104504bfab6a56,[.short [12,0,9,7]]), (unpack 7 0x45bfab6a561554,[])],
    [(unpack 7 0x4584bfab9a5998,[.ray 4 8]), (unpack 7 0xbfab9a89489554,[])],
    [(unpack 7 0x154001bfab9a59,[.short [12,0,9,7]]), (unpack 7 0x15bfab9a594551,[])],
    [(unpack 7 0x4584bfab9a5945,[.ray 4 8]), (unpack 7 0xbfab9a89489589,[])],
    [(unpack 7 0x104504bfab9a59,[.short [12,0,9,7]]), (unpack 7 0x45bfab9a591554,[])],
    [(unpack 7 0x10bfab9a894804,[.short [12,11,9,7]]), (unpack 7 0x15bfab9a894854,[])],
    [(unpack 7 0x65a69ad9efaeed,[.ray 9 13]), (unpack 7 0x65a6efde9deaa9,[])],
    [(unpack 7 0x408495c88948ef,[.short [11,0,0,3]]), (unpack 7 0x4095efdecdd9ed,[])],
    [(unpack 7 0x406554955645ef,[.short [11,0,0,3]]), (unpack 7 0x4065efae9aa6ea,[])],
    [(unpack 7 0x106551955615ef,[.short [11,0,0,3]]), (unpack 7 0x1065efae9aa6ea,[])],
    [(unpack 7 0x409554655945ef,[.short [11,0,0,3]]), (unpack 7 0x4095efae6aa9ea,[])],
    [(unpack 7 0x109551655915ef,[.short [11,0,0,3]]), (unpack 7 0x1095efae6aa9ea,[])],
    [(unpack 7 0xefae9a8995a9ea,[.model [13] [true,false,true,false,true] true 0]), (unpack 7 0xefde9d8995d9ed,[])],
    [(unpack 7 0x65a69ad9efae9a,[.ray 9 13]), (unpack 7 0x65a6efde9deade,[])],
    [(unpack 7 0xefae9ad9edae9a,[.ray 9 10]), (unpack 7 0xefde9da9eade9d,[])],
    [(unpack 7 0x6576b7efae6a76,[.ray 7 11]), (unpack 7 0x65efaeba7ba6ba,[])],
    [(unpack 7 0x6576b7efae6aab,[.ray 7 11]), (unpack 7 0x65efaeba7ba667,[])],
    [(unpack 7 0x1065519556efae,[.short [10,1,0,6]]), (unpack 7 0x106551efae9aa6,[])],
    [(unpack 7 0x1021629556efae,[.short [10,2,7,1]]), (unpack 7 0x102162efae9aa6,[])],
    [(unpack 7 0x4065549556efae,[.short [10,1,0,6]]), (unpack 7 0x406554efae9aa6,[])],
    [(unpack 7 0x1095516559efae,[.short [10,1,0,6]]), (unpack 7 0x109551efae6aa9,[])],
    [(unpack 7 0x4095546559efae,[.short [10,1,0,6]]), (unpack 7 0x409554efae6aa9,[])],
    [(unpack 7 0x4065849859efae,[.short [10,2,7,1]]), (unpack 7 0x408498efae6aa9,[])],
    [(unpack 7 0x1521efae6a5662,[.ray 1 2]), (unpack 7 0xefae6a26126551,[])],
    [(unpack 7 0x154001efae6a56,[.short [12,0,9,7]]), (unpack 7 0x15efae6a564551,[])],
    [(unpack 7 0x1521efae6a5615,[.ray 1 2]), (unpack 7 0xefae6a26126526,[])],
    [(unpack 7 0x40efae6a261201,[.short [12,11,9,7]]), (unpack 7 0x45efae6a261251,[])],
    [(unpack 7 0x104504efae6a56,[.short [12,0,9,7]]), (unpack 7 0x45efae6a561554,[])],
    [(unpack 7 0x4584efae9a5998,[.ray 4 8]), (unpack 7 0xefae9a89489554,[])],
    [(unpack 7 0x154001efae9a59,[.short [12,0,9,7]]), (unpack 7 0x15efae9a594551,[])],
    [(unpack 7 0x4584efae9a5945,[.ray 4 8]), (unpack 7 0xefae9a89489589,[])],
    [(unpack 7 0x104504efae9a59,[.short [12,0,9,7]]), (unpack 7 0x45efae9a591554,[])],
    [(unpack 7 0x10efae9a894804,[.short [12,11,9,7]]), (unpack 7 0x15efae9a894854,[])],
    [(unpack 7 0x65a6baefae6a56,[.model [10] [false,true,false,true] false 11]), (unpack 7 0x95a9baefae9a59,[])],
    [(unpack 7 0x408495c889efde,[.short [10,0,1,6]]), (unpack 7 0x408495efdecdd9,[])],
    [(unpack 7 0x9589c8efde9ddc,[.ray 8 12]), (unpack 7 0x95efdecd8cd998,[])],
    [(unpack 7 0x9589c8efde9d89,[.ray 8 12]), (unpack 7 0x95efdecd8cd9cd,[])],
    [(unpack 7 0x65a6efde9d5965,[.ray 6 10]), (unpack 7 0xefde9da96a95a9,[])],
    [(unpack 7 0x65a6efde9d599a,[.ray 6 10]), (unpack 7 0xefde9da96a9556,[])],
    [(unpack 7 0x4584efde9d5998,[.ray 4 8]), (unpack 7 0xefde9d89489554,[])],
    [(unpack 7 0x154001efde9d59,[.short [12,0,9,7]]), (unpack 7 0x15efde9d594551,[])],
    [(unpack 7 0x4584efde9d5945,[.ray 4 8]), (unpack 7 0xefde9d89489589,[])],
    [(unpack 7 0x104504efde9d59,[.short [12,0,9,7]]), (unpack 7 0x45efde9d591554,[])],
    [(unpack 7 0x10efde9d894804,[.short [12,11,9,7]]), (unpack 7 0x15efde9d894854,[])],
    [(unpack 7 0x409554efdecd8c,[.short [12,0,9,7]]), (unpack 7 0x40efdecd8c9884,[])],
    [(unpack 7 0x10efdecd8c4804,[.short [12,11,9,7]]), (unpack 7 0x15efdecd8c4854,[])]]⟩

def page1 : Sheet := ⟨1420,10994341070958318936,14685792001395968445,9216422279437327329,
  0xc0007800030006207160bc34160d888600014800002d0002852010002c46411089400350000000390004c1a00068b84c101d89874310000000121e834b030280346e3a0004400461d06c3a0f000c4001300000581d0000c44771787400330a0002e2403858000c16834640b0a8e83c26060406e1002814000a0080000241c0987400000000016000f8282803888000f398007c13008e46639000a45035198ac0c140481c6012070e8520013074340d10000ce2a188004a390f800dc131700040001f800001f1701400000f8b850100c0e4001b000ec6a6a0a0001c1e1d0c45c25170cc00210d8e026000001c00470a0147c2f0f05c88151180800003c80000150d864282c1200000391a840242e000881c0000084361619874002b1d18040003608830000b0e41c041503c00143c800006304014002e0006c00000801868011e0dc002f1b8ec6a1b088a4da0019800280b18800f000000003670038cc1c03000985600168002e35060fc38120d80c0000160001a00000783024018006415000004000050000000000181e000000c600b15808003b000803e0f0005434141c8b836070f8d45a161b0c46a041f00c6c2c1a00000001b0dc440a000ec1805230e4000d060e88e231909818000d884483e3d800540000000060038000e4002485c3e140b8787e1d1c86810000b000000d190900029020bc4205100a800210481426000000000000080000000609846090f00000000b8146a3f1d8001a37028ac003f0000000041680070111b000622e02000181e1d8f8002d040684c041b0ec3e3e001cc080000070382d00060001c000644401000746a343215cfa2200010460a040a006001405c9e160e81800001908030370a0a0640000010660800000561c040007e3e20114300f1c0144a0f1101c5637170644a340d85c4e151505862170a1640011000000c04178100016130000038240007636148bc4600380000000188183a1b1b890f411270ec2e41000b86c3912800002d11000001513800340e000a400001e8b4000b3780000000f000000607800740500094c01c0306824220e000dc0b210241e4b3e8700000168dc0000170780a0e00000000015000b038030400a180007c08170009c241e0c1206231010340019000842c3d030f490000004412350008c262c1c80456370d80000001e8007a2a0006c0000188e86e1717124100013800563e038c0000000000000e1683022141d8186c5e0a078001f0c8000e000a83c0a29000005611158ec002d0f8640037000b076031f0e8700014800ba1a1f0e072131d8e068001f8002e270b0d85e001e8745833000d400001a010400000164c60000074342014074c61e08000183c00068a8001903c0435021140600000945c36108006433140b0741e1b0bc4a00040000e002808800001d9d85a36178c8001d0003456000700000601a06c0048059ccbe2c1b8a80001110005e32100ac6e00060003a000f0e0003800064282e000e42024130507004158d40624068b87400140c47400168104a110000000330e8580000119301e3b020646a1d1a8706e001b8cc1c000b0781668058000000160e0003d141cc00061f8005200000580e14008704c0a0a1440e5c1c1e40000060005259038083e3e000e85e1e168ac0019150e0720e150dc00291e0002e1814014002b1c16c003f16000763e0011c44001d8240230000787c0c00000660006104a83a0606c3653000ec640f0005c5e0c00000021a00000000005000001e15000000c000fc4e2900084c200061b0002100050181a0c8d850000c8006a5d13838063d07898081e22800fe03078fc7c000006c42281b8d000001e848c80000034643a0000012251d800e200030dc7e10120441600000dcc0000a800a6191d850463c0007400000000000000b188000b308e81a0e048d8043f0b0400040000a010181205866000b1b01000060745e001b86c001d0008400000e800723005000121c118003200048000009070003a0e000000211128000473010cc001d000444a0f00000d4001a8d84a2e03800fe18168a43e3b000000000180000c3b0000036051f020001d108380629010f878231c000621a170b066260207c004c1f07802321f000203e110000006000006c00008b03c1d0b8b0783100000002f00054001f05800001a0c8ac14321f8e80000000f8003000048602c158000c340006c123103094760a010006619078a400180606c0020,
  0x1082400090b8000027019240007140ac563c088cc3413098b82c2f000200c2f0b8005000080280e170900072001b000007d1b1e8721e0d80068000586cae02181e01817148546c3e178ec0005148b0480b000684400080287a000e80060000d80000001c8b4ee00000001c0802010600011000001002000244707810022f0001c400b00000002b0f0b8500000028f2001e048400b1f00c003c00180000018820543a2a8580016178584e00148002400058b4003b0e01000001f8bc000000000720017184100b048f478270588400000980000000c0e808332d9a462251806050300e0003e2312888000003064000a1200004000006800001d8cc203b00084ea4e108000000000f8441b108c0322d2e898581d0003c383400000000c1703c6a29038002657008c4361b0e0100a1f088800000158005a1f0f0100a060a8dc002d000986605000500039038b83a2e0f8305c00000b4380014800002f068a400211600000001d0cc302a2a000740d0309c240d020a04c2b1886c8a33000f0f8100a8501c3600068361d00000083b1a80000001589c0e190f06c2c340206c4e2b000b0002d000044c1f318b42e0c0180c0000080007e690000c72230d0f0006d0d0604e1d0006c6a00378a4480c128006a081e8e80038038401a070c000245b0c82c06540a0540003360f800003d86844000b83c700b128304a1e060a010370f8a87e050488c003e06800c02d1486c101e1b8f4281c0006c14101684c002c000004438170505432180000022128b41834030000000160d4720507800463424804f4000007c76003b8a06419220985800150f4042d1c8c85c0e1f06c7600000e86e0d138ac762c0e000783d188681a361f8ec000510060167b1c0180000001d44833038ec12751482454280d898440014000ba16110a85c000003c00151b8d04c001b018001a198cc424b1200020280b0485600118300016000000014118cc6600128d84420000e8620a080000027000005e28000000000000b04408160a87432000003a1b00000143a1600056220586c2208118d86e0e0b1ec0c000d058000c208000052130002e00001ac082a0001c00351e8ec463c1e8b80032000003e00000600013080387c2500008002e080481033158006c2b0004c5a00030a00000000e87006001e864120a8000e33180a0d226000dc002c1b84c00090685c180015000000f15800f6190e00000241d0f424040012016000c860280e000c4000b1013434180000c000001800562a170d400011a8446413001a000141c000622516800463714044243e000006234000c4601c0000018000b898000f000ac54051703012110380000341a1800035078003a2915800ca2c108b83800048e0580f000a4ac000187806301e86800190b814f0570e86c7a00000182c000685c00001e870060d078b06a000009c502b000540a00198002831040003e1a110e000000c8f4002800000003500000520c131d404001c89c1c00001dc620a001d4b6000f10452281a8703c000007834252a014001c000c4000002800f614048bc5c00000003614068000000000b8003a151bc0020000a8843e190fca60000000401b00094001f000006000029542227000c492000000c42060a0c83e671a020303e1c0f000123701834090c03038731a91868150c8003a153a80058321b0a8000a000cc56390006c0017000b8001b108f00e0017000be25000002c2b1480022001f0500009000000000198a4001f1480c58230786400001d8e05a57120a82c1c06000042402880005d188ec5c00090800029098b81846150003e001008cf4072b86c0022010746c230a8004a4b0c0000000000a8481b0e0f01011100106407031184c1b000004c3e0002010271a0dca000130546e3a000dc0a310d80002000e94c7e00198e02639000885c261e84000170881800360e0405600038f800001700018390e89c764f1e80000121d82c00000680042001704018120b8cc000013020000004000c40812874007b000ec001d1c000000b018a05616080980021068fc002d120e868081f80c1c32001a84632108a800001884c6a14000c0000c0e8b04400178e00015158a4380013020523a1e0400012000005212000c8b03b000005a000d00012001d8d400360d89c1c000d00000001707800221a83cbe000000000180688c5a1c118dc16291f82874001b800a8371a024000c008d0001102000c00015838001b111e40000,
  0x1c0a38070100015150d8002f0e838742800094580005908c42d0e0b422091d0341e0c1700000180e8006a241f0242e00000f40006000942e11190001854000880a1b1d09400080d8000c2e0001c122b000002a00010003620000002604001a06a001a8000e62001ac0009000000000148c04c000000c780000090002c000f40024000806c3c02000003e0013872031706c60092c0002c00000c4283f0007000320008c4a3c1b8b8341b0000078781a874500003000740e06898de20000001a4c0004c340e020000e0016800561a0f0a4000c080dc1c000c85400002885448131b000001b190e01404000607c00000481631098480036000c428000003c001d07890001400000001c05020263e048b86e37250ac32111983c701f0508800000003c74001b08c1e5a118a8360c0e0000038188344213018009e091b8000c3b000f42c25358ec0000000006c000f8e400001b8d83a001d808422d159206c00000385610058e85e120380028002c8002615338c444200b00000001d8002c010000000000b0683a00051940000000504c331f800420c088002e090002424350006c380009844003213058a8000f08c2e3e08058622d000a86a08159487e272c8400000140fc5a000002c0000290cc183f000004c00190e8007e0007c0000000dc022d1f0007819180009c2b0e8000010050c82406000f86e3c0004800000c88c00000505c5a39170007020098f006120906c3a10000d84232030440002010001000000001432080a0dc00128000000000001c00000a0003c000a4002e0d00c2c00138383200108445c0000008022c1f80040730000000011601c00001d0006000000742629001380013148c8502702000082b140b400001a000ce000e8e4003c038903a18028e872020d8747436100d42e051207c007d00000182e050002c36171483a0f181980a000f00078000500400001c85446150e0c44000000ec004c1e0f844200d008aa2b0302010670016064001a0ec14363d8380000178dc74001983000000e8000018198180011001501c000183828031918c761b000142e0000074301e1c800060000018423f051e4563601000b422000005847129e01400158005a00180b8182700000003b100c00a3b330ec000b0d0b8086b0000000640683c001c05000623a2c0f4680e1687c36001e8780037030001e16030884a070003c5c0e1b8704600110fc6e00000000000038c000090d00000231c8944603000cc223c1d0905c001e0941e100b8a83800000042e04380bc6009160c80800001f0000e080003a00088d83600128002400359b82426198ec30000000000100d08c001916000000000164763506000180c00080006e1d000000c168002c32000ec7a232a92c002d1600056000011022270f00000000d02c36160002c740007058083b1408cf6251985070371e8a4203f0009c0e001d800001c1b800fe270b8701a190d0a82e210c800000d100007200060002c270d87c00001d8287c13088d8000200948541c1e0cc1c00000006200120004e340006c5a001f004f0211800040182f80000001d800003e1a000001c0b8002224108ec661d16000001f00008440e000445205118ec002b070484a1b000bc4606140001c1c0d00000080505c003511000140000010501905000901f0000000362f0003200108b8fe2e0a030423c00000682100038362d168b80000000002200000b000350000076391088c0000000fc5c4b2e8947439068280e21170283c1d0c00054051e8042c2c0d0a892051201c00000000030170000010330f0945e02168145627020cc761415800003700138005a0b8ec00160005476001a0045c14048b87e001b8ec2a2f11000200016800fa213f9901413001fc0a19168a0722d1e1ecee0013808001f0000000001a828341200000783b0a094002f298d02400101e456590003836000200000000001400000008c8818078f422002f88c000d0005c00761f08076001d800042c000400238120e470000016050273d0b8000000000560900004000d170a426391b9002000130d44c24089301c1d000b8002c02000222e1880000310480000000a820be001e07400120b8200e2c068280013080a0283a0d900263a000fc3622001a852090a964082c1e17c54000985c00080008c1e001e8001400158cc0047188005c2b1601ca814338885a3a0d81c000000038002e028bc2a00000640c0c14000c40017060002d,
  [
    [(unpack 6 0x65a6baefaefb,[.ray 11 14]), (unpack 6 0x65a6bfeaabfe,[])],
    [(unpack 6 0x95a9baefaefb,[.ray 11 14]), (unpack 6 0x95a9bfeaabfe,[])],
    [(unpack 6 0x65a69a5965a6,[.ray 6 9]), (unpack 6 0x95a96a5695a9,[])],
    [(unpack 6 0x458498594584,[.ray 4 8]), (unpack 6 0x958948549589,[])],
    [(unpack 6 0x408445044854,[.ray 4 8]), (unpack 6 0x458440544804,[])],
    [(unpack 6 0x152162561521,[.ray 1 2]), (unpack 6 0x652612516526,[])],
    [(unpack 6 0x102115011251,[.ray 1 2]), (unpack 6 0x152110511201,[])],
    [(unpack 6 0xbfabeafebfab,[.ray 10 11]), (unpack 6 0xefaebafbefae,[])],
    [(unpack 6 0x6576bfab6ab7,[.ray 7 10]), (unpack 6 0x65a6bf7b67ba,[])],
    [(unpack 6 0x10211501bf7b,[.short [3,7,7]]), (unpack 6 0xbf7b67266576,[])],
    [(unpack 6 0x102115bf7b67,[.short [10,0,7]]), (unpack 6 0x10bf7b672665,[])],
    [(unpack 6 0x65bfab9a59a6,[.ray 6 9]), (unpack 6 0x95bfab6a56a9,[])],
    [(unpack 6 0x40844504bfab,[.short [3,7,7]]), (unpack 6 0xbfab9a8995a9,[])],
    [(unpack 6 0x10211501bfab,[.short [3,7,7]]), (unpack 6 0xbfab6a2665a6,[])],
    [(unpack 6 0x102115bfab6a,[.short [10,0,7]]), (unpack 6 0x10bfab6a2665,[])],
    [(unpack 6 0x408445bfab9a,[.short [10,0,7]]), (unpack 6 0x40bfab9a8995,[])],
    [(unpack 6 0x95a9efde9dea,[.ray 10 13]), (unpack 6 0x95d9efae9aed,[])],
    [(unpack 6 0x65efae9a59a6,[.ray 6 9]), (unpack 6 0x95efae6a56a9,[])],
    [(unpack 6 0x40844504efae,[.short [3,7,7]]), (unpack 6 0xefae9a8995a9,[])],
    [(unpack 6 0x10211501efae,[.short [3,7,7]]), (unpack 6 0xefae6a2665a6,[])],
    [(unpack 6 0x102115efae6a,[.short [10,0,7]]), (unpack 6 0x10efae6a2665,[])],
    [(unpack 6 0x408445efae9a,[.short [10,0,7]]), (unpack 6 0x40efae9a8995,[])],
    [(unpack 6 0x40844504efde,[.short [3,7,7]]), (unpack 6 0xefde9d8995d9,[])],
    [(unpack 6 0x408445efde9d,[.short [10,0,7]]), (unpack 6 0x40efde9d8995,[])]]⟩

def page2 : Sheet := ⟨519,10587087932763837389,1765960238535243310,15105375473590162064,
  0x606c2a00014000000174402a068000000090000000000d42c0b0c0000012048001833078004a080b87c2c0011000002b000f0182a1d8dcd6000f800543b168406826000987624098d4d42a048f8001904020180c000006c2b0004800001386c421d23008fa09190ec4407398041017020e826620b068aa251300006160a0003a0b1d0101c4e1a8b0022e1699c0013000003e75000882c32000d46e421e814321d000e400251d0b02c32001c4000e0f898506b1f8d4003f048a48832158003c04168340e0e00000042a000f8003b08800400000044242b048240856000ac707d048404e73191340000120643a1208000141b000005c64150005c100005c7209360006406248f43e0000038741a000003a1a3c8003e000d87470001e8fc205c090805a000d0b8723b100c43a00000d8de2104188ae263e8005217108d8000a028003600070f01e00068d42c25040002e1a09800645e0007c0000150441a000900000001c8a8140a1880000210c0e400000014400270880c2079120003c00360ec240e1f0342a001a888063a0000c8625028044a0b0f000662b0a808000c0e0c80000048e83e181d8000000020801403230002065138d8200e000000000000cc36000d84c681e1307c562700000683b0309022170007c0020000a03e00199f0242b000cc76001189876000e014003d000987415160a02600000600039000586037170001c033d81400121c00008031a00000381d8b4643f000184e38001482e271700000360e000ec3e1f80000240b000023714060003f00000ec070001c2200000a85a00120000000,
  0xc04c00000d4340f0000000000b004001e001582e321d0f8003900060700000000002c00044602114800f400160982e09038f4081b0081400003b800d40a07844043800098da000507828000000820001d850541e0f05c20260e8dc00191582c30000914c000828800003e1f8004c2e0900034000200094020000026000d038842b090142c0300000380d068680e001e000761806000000024000002e1511400360006c38090b8002620288580000000c4000113830583a3a0700004000605a000f09c00000a84000141d8005c11078000c251807c0600060a40075000c4a63e000009200058b86600080045c3a00000ca3c0f80036000411c640618980341a1a128441e000d80c25000582a00040400000171ecc4003e8d06e000b0005a280a8c40000290005a03001b000000000006220003c380a188c45a001d060860000060000e000fc00342b8d872000e0a04a2e000fc4c06138104859168d40000068005a001b840c62e0202cfe2f000082e012f000180e028881a0d240f80000130c4040002884243b1e0f81034050382a0d088005a20068100000130843455018844413088b8be09000000e0c1380000390000022040000006000f8001024000ac421a060745c00120e82a00038b006681792c36000000000221587c1e003b858542c1102400200f0ec00430a8fc383b1d0000c1b09800004b368ec14000009440150c800620d140286802000f0761d000283a002f8e8c21711854000c0a0a40004000e40013068006a63168a4002a0884428001408c7a2b041fc0000000f8000c000304c2e170042400,
  0x120b000102f1b84400371d0645c37000e0161b01000600000098003e168083811168ec00003d0307200300dc0002380001026140000000000b82c7a340001e1a028004e402e044000c1980068310004c0a1704028002e0d8ec1820170942a00318b80609140002c2a378a4b83b0005800000004c7637130f06e2d0980000751690c462a000a400000c8c43e0008000423d000002205000585210001448c001b0800636000a03a24188ec00250a0002a00008485400190f4002e000183e22148f80013050000000000247e0a0b8f000000d0001206000645800028346e3015800001d2e0ac1e261e018000000800003f140ec002b1305c5c1b000440027128001e45050ac0025198b4022e1d8f8141d1102000000b02cae21090009c2e1d8b04e091f8001e001b0c4000919044543a1b85c4400138180065060f4001d1789c0022000006208318f06e0a06800240a210002c22120005c00090780000120540000000000021000005c000d83836300c0800047031644a0000000763b000005000040b400000c80c006d000680000170144e000002c70021d000002700000841b0d00032000a800700019048647b0e0006c37010a0a6090b84852001d03800000b80022001300004380200000110b8a8001b000fc22150b800003a12000306a040005800000a80016080e010140a0486c47000b800360403c280819084440000070002a0100056000b8c400141d8804c33190ec54000000000341414840001e0a8762e098f82a37048480016000545835000000000150003600000ac7405000e04c00148400000,
  [
    [(unpack 5 0x4084459884,[.ray 8 9]), (unpack 5 0x4095548995,[])],
    [(unpack 5 0x4084459859,[.ray 8 9]), (unpack 5 0x4095548948,[])],
    [(unpack 5 0x1021156221,[.ray 2 6]), (unpack 5 0x1065265165,[])],
    [(unpack 5 0x1021156256,[.ray 2 6]), (unpack 5 0x1065265112,[])]]⟩

def pages := [page0,page1,page2]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

def beginNode : Node := ⟨depth,seed,holes,allMask,[]⟩
def n0 : Node := ⟨5,0xbedc7a9806043210,0xa1,0xf888fcc0f980f080,unpack 2 0xbf7b⟩
def n1 : Node := ⟨5,0xbedca09876043210,0x421,0xfcc0fe00f400fc00,unpack 2 0xbfab⟩
def n2 : Node := ⟨5,0xbedc0a9876143200,0x803,0xf880fc00f8007800,unpack 2 0x15bf⟩
def n3 : Node := ⟨5,0xe0dcba9876143200,0x4003,0xcc00e0004000c000,unpack 2 0x15ef⟩
def n4 : Node := ⟨5,0xedcba9876143020,0x8005,0xfffefffdfffefffe,unpack 2 0x1521⟩
def n5 : Node := ⟨5,0xedcba9876103204,0x8012,0xfff0fff9fff3ffdf,unpack 2 0x1540⟩
def n6 : Node := ⟨5,0xeadcb09876043210,0x421,0xcc40e600cc008400,unpack 2 0xefae⟩
def n7 : Node := ⟨5,0xed0cba9876043210,0x2021,0xe600f000a000e000,unpack 2 0xefde⟩
def n8 : Node := ⟨5,0xbedc0a9876403210,0x811,0xf880fc00f8007800,unpack 2 0x45bf⟩
def n9 : Node := ⟨5,0xe0dcba9876403210,0x4011,0xcc00e0004000c000,unpack 2 0x45ef⟩
def n10 : Node := ⟨5,0xedcba9076483210,0x8101,0xff01ff98ff30ff10,unpack 2 0x4584⟩
def n11 : Node := ⟨5,0xbedc0a9870643210,0x841,0xf880fc00f8007800,unpack 2 0x65bf⟩
def n12 : Node := ⟨5,0xedcba9872643010,0x8005,0xffe4fff6ffecffa4,unpack 2 0x6526⟩
def n13 : Node := ⟨5,0xe0dcba9870643210,0x4041,0xcc00e0004000c000,unpack 2 0x65ef⟩
def n14 : Node := ⟨5,0xedcba9807643210,0x8081,0xffccffa0ffc0ffc0,unpack 2 0x6576⟩
def n15 : Node := ⟨5,0xedcb0987a643210,0x8401,0xfc04fe60fcc0fc40,unpack 2 0x65a6⟩
def n16 : Node := ⟨5,0xbedc0a9876043201,0x822,0xf880fc00f8007800,unpack 2 0x10bf⟩
def n17 : Node := ⟨5,0xe0dcba9876043201,0x4022,0xcc00e0004000c000,unpack 2 0x10ef⟩
def n18 : Node := ⟨5,0xedcba9876403201,0x8012,0xfff3fff8ffd0fff0,unpack 2 0x1045⟩
def n19 : Node := ⟨5,0xedcba9870643201,0x8042,0xffe6ffd0ffe0ffe0,unpack 2 0x1065⟩
def n20 : Node := ⟨5,0xedcba9876043021,0x8024,0xfffefffdfffefffe,unpack 2 0x1021⟩
def n21 : Node := ⟨5,0xedcba0876943201,0x8202,0xfe02ff30fe60fe20,unpack 2 0x1095⟩
def n22 : Node := ⟨5,0xbedc0a0876943210,0xa01,0xf880fc00f8007800,unpack 2 0x95bf⟩
def n23 : Node := ⟨5,0xe0dcba0876943210,0x4201,0xcc00e0004000c000,unpack 2 0x95ef⟩
def n24 : Node := ⟨5,0xedcba8076943210,0x8101,0xff30ff80fd00ff00,unpack 2 0x9589⟩
def n25 : Node := ⟨5,0xedcb0a876943210,0x8401,0xfe60fd00fe00fe00,unpack 2 0x95a9⟩
def n26 : Node := ⟨5,0xe0cbad876943210,0xa001,0xe020f300e600e200,unpack 2 0x95d9⟩
def n27 : Node := ⟨5,0xbedc0a9876003214,0x830,0xf880fc00f8007800,unpack 2 0x40bf⟩
def n28 : Node := ⟨5,0xe0dcba9876003214,0x4030,0xcc00e0004000c000,unpack 2 0x40ef⟩
def n29 : Node := ⟨5,0xedcba9870603214,0x8050,0xffe6ffd0ffe0ffe0,unpack 2 0x4065⟩
def n30 : Node := ⟨5,0xedcba0876903214,0x8210,0xfe02ff30fe60fe20,unpack 2 0x4095⟩
def n31 : Node := ⟨5,0xedcba9076083214,0x8120,0xff01ff98ff30ff10,unpack 2 0x4084⟩

theorem parts : openNodes depth 2 beginNode=[n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,n31] := by decide +kernel

theorem portion0 : passes depth pages n0=true := by decide +kernel
theorem portion1 : passes depth pages n1=true := by decide +kernel
theorem portion2 : passes depth pages n2=true := by decide +kernel
theorem portion3 : passes depth pages n3=true := by decide +kernel
theorem portion4 : passes depth pages n4=true := by decide +kernel
theorem portion5 : passes depth pages n5=true := by decide +kernel
theorem portion6 : passes depth pages n6=true := by decide +kernel
theorem portion7 : passes depth pages n7=true := by decide +kernel
theorem portion8 : passes depth pages n8=true := by decide +kernel
theorem portion9 : passes depth pages n9=true := by decide +kernel
theorem portion10 : passes depth pages n10=true := by decide +kernel
theorem portion11 : passes depth pages n11=true := by decide +kernel
theorem portion12 : passes depth pages n12=true := by decide +kernel
theorem portion13 : passes depth pages n13=true := by decide +kernel
theorem portion14 : passes depth pages n14=true := by decide +kernel
theorem portion15 : passes depth pages n15=true := by decide +kernel
theorem portion16 : passes depth pages n16=true := by decide +kernel
theorem portion17 : passes depth pages n17=true := by decide +kernel
theorem portion18 : passes depth pages n18=true := by decide +kernel
theorem portion19 : passes depth pages n19=true := by decide +kernel
theorem portion20 : passes depth pages n20=true := by decide +kernel
theorem portion21 : passes depth pages n21=true := by decide +kernel
theorem portion22 : passes depth pages n22=true := by decide +kernel
theorem portion23 : passes depth pages n23=true := by decide +kernel
theorem portion24 : passes depth pages n24=true := by decide +kernel
theorem portion25 : passes depth pages n25=true := by decide +kernel
theorem portion26 : passes depth pages n26=true := by decide +kernel
theorem portion27 : passes depth pages n27=true := by decide +kernel
theorem portion28 : passes depth pages n28=true := by decide +kernel
theorem portion29 : passes depth pages n29=true := by decide +kernel
theorem portion30 : passes depth pages n30=true := by decide +kernel
theorem portion31 : passes depth pages n31=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by
  change passes depth pages beginNode=true
  apply join_front (k:=2)
  rw [parts]
  simp only [List.all_cons,List.all_nil,Bool.and_self,
    portion0,portion1,portion2,portion3,portion4,portion5,portion6,portion7,
    portion8,portion9,portion10,portion11,portion12,portion13,portion14,portion15,
    portion16,portion17,portion18,portion19,portion20,portion21,portion22,portion23,
    portion24,portion25,portion26,portion27,portion28,portion29,portion30,portion31]

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R7
end FileSummit7

/- Summit8.lean -/
section FileSummit8
/- Vacancy triple [0,6,15]. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
namespace FourByFour.Fence.R8
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := [0,6,15]
def seed : Nat := 0xedcba9870543210
def holes : Nat := 0x8041
def depth : Nat := 7

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

def page0 : Sheet := ⟨4151,8090438196194095935,164961578975236166,11717632178935301006,
  0x5c5e3e170cc0020140047e6d00000600012888002c000005a140d098e2101888c60271c08400a51202c00220b830621c000b0180009890000009000341504098703b000283017130b040000687c3c001e81800000d8006024059dc4e20188202832028940036160007a3e1f0e800380600086391b8a8300a072443225191a432200c838280f1285466361a000742306800609c000bc0021120007424100e438000a2001c371401c0067098f45c00078505614000c8780d131585c000f0804200000a81e04000002e083b0002a120e801642f05010161e1e00020001d06800074f0f8463e0e074000a000000000038004e8d00080001c170a4000d1c80146000c8749443050ec362219000001d000b8160c078e8561f000000029071104a001700000010180000005800000003e0d01a2d00158003c0b0004e02002f04c280002830001603c161a1a8003833000ac343d170c8041b00070161700064ba0b10800003d000c83c000f044000021020360f1e0c872090086000340287c26000e8f02c000705c003a1b0c85a00000342a030000000120005c8a1812800180f178fc000d0e9ac58251a820802d158549c071c83d86bd199a800360f8007208050a0be37128380023120001e000a86800390f0005c66170d80010110880000130981a311d000e02d0f86c460c0003cf42e1d834000006800140014834001c460ac06b1000a014171f0100c15000001c1b1d02c7214070e8603b0e8e80009440d00811190ec6c3c0c000062d168004c0001800003b020c15e34070cc520018ad038001f1ac720201000220000040382c1483420011e80c76b41b8cc0009000a0000d0a8b42810170d400240b0ec762d0e8d4762d3b0d5062c0b810741f002241a00060c8381b0d0000e000d8005a005c06c1c250c0d800000f0b8000a5c8006a1e19058002c1f8b000001b0441431008d80e000f800000f150a04c37111f00a3200009b83e0b8100000132f0780000000620d001d1441e018105c240e85c00211c84c1a00118ac56371903c7207078cc041a1e06cd03c0f01836290d8b00022000003e05080d94c2e0804c48000015452000d81800230000042380704c662e47800582b000187837000006c000e8e47c19002003c000a800582201800d0004f9102c00000a46c000f000002e1d8005e03000501c370c0dc523400000020012019de000c86c4e295e2407a0000008005c0001c66000f81818341d08c3009050000667120887a0d1f82400970d0f000171f0a4002f000007e8d000007c30258000099080c460081f020141d17044003c070584c031700054171786008290000c2600000d80000008e80a3b3188c003b00000003f000d57e2b000c844061f008761a17078000000000120e170003a840020c6c241c0ec6427040bc4a01018dc0013530201e000189c24330000060190601926280601400350a8002229000f8002e008e42224000000000488001a63170b844060b0216c272a800007609830da26070605c000006468300607400021982c52160c0f80081000004cb60d9c81a11000ec1a050d05428350f0ddfa1f09094000b098782c330407474131b990581b0b0386c3700000400a00000482c000007e100f80c5800001cc003b000019e00000dc3614110b8001314800d8000f8105c09000005c000d0001037068d800341e8d400380f86048005806176071481c6698000387c020e0982624170d4123a0000000110d8e87c00000009427000000020160905800000585a6f190000013170000001000007216438e8743d1f00048180704800001c83068000009c5c00000005a040d8800019190c1163a398001c04000000019220d05a081685cda3907230006d0007400190604434000d8f8007b14a3972000a0bd1800000e87a00000d85e0d1f80050ad1485c560d4e8200407038042a2a0000000620f9f876081d0843c22040e454385b000ee3b348042e250b8cd0e1400218002b04000002c0b0000000048d81c0800000580000000222e000906634000ad5209000007e39798001c060080002001580000061b894006517830361e1c0c40003000000e0d1c0003a300002854190002446375a80000390f0dc00990184c68370c0007c3200000003612a245a8a198000026000007a091c83c142e0f8b864201a8dd0e1e1a0f00a251b0000038003fc04301a8005237068000223118503c3800080180035000540000018003510800500b1e800ea2810000000c13ac078000505830081b838000c000c00400000f06e170c1cc0029168300a00000ec28000008428001a8c4403f0f8a8003c09000000008884000d140d4000c1504400340d098580000000002900000600d000002082000dc30150b86c1a860409842330389418000f800540e000242a051c0d0001a070300000168fc1e09028602a1f00028102e0d8b452630b09c002f05aa0002b2f058000004078001703000003b1b0ac0c354c045402d0a0ec04020e8986c0c0a800683b0f039620c100005c0e1901c3c360380000190d078421b000684c0f2c0001c79118004a31000d470392808c880e1a87916000026c62140002006004e0e418001d88c001c1380076ad2d000003b5b8a40a1f0207c6600508004024540585c0005a9468010f06c1e290019800310580c22001b000001909000480016000003f00088520c000fc0c28018cc2c520808c0008048040e0d130504a1e0902078001c8002c180e000000e0b184761b0a01000001584c2a000d8046e00318002e071809d7a3e1c06c0223072f0101d0509c000b00048008b0f0107a2e09898202d0d8007400050e000371389896000016426261c8dc6a2a0004400360f83c5405488282000003ec2400130780000000503c0100000000e140e80000000000e000003800001b8bc00291d0b826002a0e404303a204dae4120007029000003e3510000002e1d85c261c0801000340d03c56321b0c05200018005aed0007456040d0f402392a858b436068ac38241b81c6800188f0001b1d8b04e000600000002e85822060106c52000cbc45a00008b0001a198c026120103c001d00800003b1400020310f8e40600148dc9a35000d4600e018001e0100298001800024000d050fc4c21000947285188d440000b8e400420e088129e342a064350807800150080012311704846001709c102400000002c0a00052221a108362809000000e1e85c5a1b000947000050b408000004c5800000b400001c8c8163718ad428131f80000101b0c4500011aa40c26000cd4cf850800461b170000032168f0000d1f0b03e36110bc2a2d000000000000ac002e0985c740014818000c382bc10090d8385200000009ea200038582f198e4480007800002d17800000f0004836324b00000001a0dc401b0a800002e041bc00001037c542c1080000040a0a82c32178b40029048c8000000aac000011868402f000a46e0002000602e1d8601a25749240000078d4763d000002e1b088b06000000b82a0c0008828010000058001d000b2000c0b822291411c00030933c002b1004c340b12000dc000005800061b0c45a351a0b800185b0d000151b04c126f00000362c1e88818000006c78390001006061f8b0003a1a87c38001206c64000000000090da34d400058ec00001009c6693488d00000000f0001f1280018050f074565e018007407128882a29168e81e00120a45c005b004402200024000017039642b000ac001d000001013488c00c0d06028263d0f00000280a0b000001b0a00081001683424000ac0090028001224000244c1a000003600018f0160f158449c1b098944e0007074240a020e45a102600076004900c003b000b0002d53000722c1b0b80030158e870001404c28a50180008363e8e040030b800003b158842200000c47800000dc00a11c8c4d22d1e028000c000047000058d800351a0e84e001d04000350b0f40a320f39854390d8e07815320e02c00019a004230e000d4090c000000f00000e83600000003700098543d2384800840001c00040000022061500000930525c34000024c2e371d0001e14238185cc53b001022e05088343d000c00048060006a55188c91421000000003040003e321b1f822850b8001012000007645000540e2a120302c1a0007c002e01890000d00a18084b188b40838020e0740408800283e188e4001b148002c1f0002800000b030241a0000050020f8dc0003080008e0804064600000000582d1b84000010003000100004c481a039e8121301840581b0009072000000042005c000d8241685c62201b81c1a34690bc120e0015400141b0e00203378e46a06040dc483f0a8bc32000399458190107c2c181a84c7c09000dc1428188d4043710a6c00251e85000191280000161180c723d0a0d40819000cc0004000b420190029416280e05844000e8002800510580c0e0708c300e130002a2d000187e0b098b01400170dc581b0000000d41f8e45a0007800403a00029160b0700074221583800060000002361d0d44862000002636000001e39138002e37140e4041a1f8a0787b00000000612868340f1b000001a000007eb8172289a3e108d03c18018bc2a263e05c00601f8680c001783c00ac150e000000002c34290902c003b118144c07518bc1a001b8941626168004e001b0004e190a8344400000b8760e0c0c46837000000099100282c0f198a452520000052061d0f11e360a0b004001d97c3629000000a07100b84c0000078382e098bd5e0a1d07c1200000000010078b07e000c980182e0502816060002c3616070b876250002c00850005c1823188a868120c03c00000f0344600098e43a33150387a17000d8002e068f45214000b15a14098b00a2a130747020180000010100848c3b1e8ac1c3307044002a1116c000b708ec0033158ac380000004000c0000c302d0206c70221082000001f001660f478c4040016800000005094002a00000005d000001c344f06c003d1d800002c120001204141d43400001a04c3e00030063700048081b068d0145d17000e60000058701a008cd60004e80034050015c00001b8a82093000000009090000c2451801ce1e030d47619190013a0c0000c5c001300000741a8b02027320843c87048b8ce290e049ac00022187eb8040f83c0d168085c130b8500029060012c49002981c2e0d00056000008d5e20001c05a00000e4363419028441569958342907000461b0a058003f00001501e0000000000d02c001100000202b170a03e21120a0b42a3086430000f28800000000c40200007428001d0007e02000ec28001d80014380f0007469001680000000000a000e88800001a8d0003d0025000320002458a07c87822001c884120b0901c641a07000240f1a8319a020f8b4000d000007a3f000440000000000007408dcd213080285233000004600148f42cad1000074267c0006c19000803a17050e83a3a08000662c008f0763f11864323600024721f1f85c721e000740029140004a0f018c400101d8780006148a1280c070004e1e098083c07000f40017000805c10100b40057018005c201f00000001a8016628000000224150842c11128e8000808000000d000a87e481a8a0d22d048006a150c0b8583c1a8581423000004000000dc00192b0007a0000000203a0b8e050000000000160d0704436190dd0e001e9c4423f03210682e000d872121a8d0001f1a0540a080687c701000030c4240f8380018020000025000c8763a000d80a001682c401b0a8d46a00230f40e39128dc0a33050e000100000000930d8ac6e3500000ce1f0b8802c010e0680a0f19800280c040180038188000019198643c00000881200000682e7f09068463a1485c742b0203c5e00000006600000f8001a1aa4c003c00044443e00054d4361f8307a320005c06397fa602a5f000000000050a000001807c300000045621e1e8044c3c09800182f0b0785e3d028854000088b8001018000203b13000000d320a01a1e0986876002c17800000c08c442b258004022078000228000ac2e7d1a8002a020f0ed50340387800151c00c6a00118385230000e82a370688440010004c5893000380008000f4662a000bc600019b30623f6b08844005495c4e341b0003600000cd0836038900a210d8a024281e0105c082d8201c310585c0000118586c001884d6622192346c290019cdc29000fc12310b80008001a8086a1f041a47c670589c08070f0f47217000003e97000edf200198016a2a1b80000121f8c800001287c00001309c642f0002800397a8a436001b0953e33091686c00000c44a00000e42e290000030000a8186a00000085a0000000161e000004e1a000007c0f000d02c35000b40616108004ea60784c0000050f876041e8a0701b1a8702e0e0106c00001d038341a059e81a0c18000001922034529a060000e0d078505024360dc1a000c83c6e17001187a0a0003064332a00826161d028000d000004611071a442aa0026806390006800001c9906a0e3a8000028120c446000102c72190c8000a3e,
  0x303a00150b8003d020cc4c003e83860001d000000000038002117184002d098000c35190006000190c8380006000542d00000001611800520b01008003e220dc00301e09c007b03888000f0e8b074351529c5022000002620000005c28188000e000d8001c0e048004e4a1c00030040004c0032000b8002e0000000711f00076861b0000041000800014000b83e131202c5a281f068000032019140025800362c00148201b09a683a3a330006a2a000046200003b400250d00128364080000000c8c4dc0e00048140006824581d0f86c120a0186518a11380000280006000231302000021d804d2051a0704e001c0bc0e310681c5e1e000244a00128c4062b0502c00f61d0b46010000001a00188801e00000012e0d1d0fc0600000005cbe0b06c001c368f070391783c2a1b00078581f018007e0c068ac00190a0680a100b8683000228011e5b080d800000000018001780c1e000e0400037050342a080c0004c260f8d00062190247a001f08020311a8d85c00100c81436000295c0d1b82418180003414170000062353c01c58290f000380410848682144054100d0003d982c189489c11110000e35050243418102240014000c46e0a0d888580f110e83a3c1b000006b158e800000001400291e0a01c001701c00270d8b8000a1ba785e161a0b86a2f0000002b30f8000e0f158d47abd000dc3a0012840fe0a080000026118e41000000385078188007c0e0a94c02070c8c81e2a1e8847a0013030127b070d4763a1a000002a0ca9c0e37000fc5400000a81000108006829178ac000015018480006b9c00351a0042a2e000002682000003823000a40023168dd4608000002e3602000080a000781a360d800283b7b0003600108701000178a42212000004c33010b41200568007c001a890000c1300036005a8001400000686c0f00000400015014201f0b8000000130001400161f464000d8003c25390442a3f162d5321d1400c72001e0dc7c00110003a2f108ec7818060b474390006c4800000f02a3b1f000202a000d41e7e001d400001b800002e0386c1c2d180f80036120a85c002f8000000072d80000000544c261705c00061a04c002517800461b0001434091b8007600160000829000cc00201610874001d8641c0b000980600002f04c3600080480000048b006003fc6805000000400060507a001500000000b8305c12168147c00760083200010005c30000881419000d470000011418003a8b46c07000000002070006a3b738d004010b1e8004c020bc58160009c0014080d000200f800441017800d0751f8005800108b86008000d47200010c4000002888441000070003f1f004501f000e02e2e0b0ec001a06880000f09a7800370002c001a570bc62000007c1400168100c001283000001b81800100f01058a61a8216e290a074561c0a818000e003e05800160006c304d800000019800f62c1c09036ab148f4740006064662500000043a7e8c80e362b898443a0c00c7a7f1a8286c0d158a80000068247e291b0585c1f000ec7e000a8a8060a1602c00261b9d452340e818360d1a808000015000f216058000000000a000ab02800443d008307c280000020100008c1c3f0f80000370000cd000000c40028000d82a2a1b0186a0c00070642e001b41a00040d41a7b0db7466001c8018479118807e0019000004316838962e040a85a961f044041d000011c00000b4760200000302d108005a39008002c000080000001b0f400001b02d1812088484263000a876270000000000583400000b8146e000e800148c050c400391180050007689424000e8b83636180983600020147c0012005742c060490000000a410181700c00f3000b842130383042180008cce000d028141a048006e32000245c12000b85c2500000101b001c8003000028260018a7812001004c7c1100800001c1d8000c3b170cc00040c8007e371a800780014801163f0000c00310003000b2170fc001a3500000ac2000c0034098fc6a0f1a0e82c25000e85200050005e1a068005800020005c33000700000738004e3f0d8007600040280016000305a300e0001c0a16800001a020d81e56168400006081180000000d02a2a1f000d60b0a0b068970803458132383c7a0005800003b1809400220a0ec103a068005400248002e320009c74000a87d6235500dc3021040ec4c00000e8000e000485c3a1b8b80022028000222160b83403558d0660013a14667b0982c24000003020027f8140030208c8007e5f85018000188c0000000303e56002d4602c16a9c4a3d1805c4c31000fc5c3a1a0a43c300c0d85805040442c00082a800000b890642e140000a101703800240f0385c34068000000140100008088e84022000d4160000000722e0806476391780000190000044102e8f844090c8b55e001c088421900000043c1f0783c00002982a1f0f82000d30e098502d000a01610380b8143f3c0e85c001d8f404020db24002511800223e1f8d84a160b000220000048401400094be351f8001c1d1d038001a0b8ac0c1a138003222000cc300e000480032428984688000fc0019158b412261d800702c058b8022e001d41e240005c120f1f8a02053000003408198dc367610030000c198b4003e002a41000360484a000b8386c35128000016000f06c00000e40000059812803000f020260583400240c90800381d090f2001a0b470c40000c22b81395048131599000000b0dc3600000e8b60a0800012000900012000b80000080780d2e3012060001b090cc72b002018000f108781c6c1f0586e160b80000380b340d400018707c2c230441c281d8ec001e1700070000b8005c291f02800160909866000e1640035000ec6e000480020000008804380c818180013150783b00000ce285c0401812060bc743a0008c00010022000000c0385c001c2447600000e4123c338dc1236002a4621f1e8cc44110f869de340f8c80430070f9583105800dc78000e8188c190108e2a00000120b080006e0a1c00000230004c480005014003b01000363a0388c002f110004a1f458a8463a1b8e46c000d001e0281a8e9300d028ec261f1b8a94c2a108341c323a00120261b8384c00088f40020040d800060020c7207178b8504d03800fe2700000000c0202c003c000002c042583c0035000d8ca3c000184e1b130b8782a16a680c1e000440000170004e27082100e17158001e46000000083178047e1b1985000210000078001789c3c3a0000c00001886c9600050480000028006a00080f0d21b018011e230987c2a86170006427000a04c8b15000000f0588400fb0b0600000010e0080d168a8000006801b62500098da33198003e191f02c4e100d800361911888700c0e8010c2f0f0000400158c446180007c102e508000066130c42e1b048dc722d1a00042005b0c400221702c0e0019018005d18800541e1d8010a27178b000323b8006a000984074000c0091400040a400001526d541b00000003405800002d000344629000cc5e3a0b0d42a21120840003000d800071900022370b09c3017170c89437000001c2a000047e00000000005020106a000504800740d0d062361b0d816300f0a0000a138007e190786c12300001c303b178bc961b00000003900000382c000bd3e000a000ac0e0a0f06000000e87600000000000158006eb31f8b062131014000160f80000001a804280018000283a000003a0010800380b1e8cc12001a94c06290d834002704094303b000306807030001e2b00000161d010e006010602c6c0e1702460001a0f01006000b40885188d40069000006618000fc7a000900400000183ca259080042a0d168ac4833030604c00198005cc30002838325f8c8000e078d4000002035660424800380e1f85c0e0000011520000000001c2e0a8620000014001e0b9040038070c058301484400001f8b4000000000722d098001a00000005000000000020460007c0c0a80008370a0bd5c381d8002e00000e85887000006494000d822000002436151d11078363a0343c1f0000054111d8003600090701e2d1080026003787040b9000010a6d11800762a00000003917800461f18000384f06074103e063b876640180000401000022003a01c0000148bc000000050002e048a8580e1b8e00021050ecd8ae000151e001407014dd0b0bc001e18000040006000522600058383d010a84a3818af022000f8000000000940c11130003000000c40c6e0004400141739858001c8e8123b1c0a81c0d000c02400180b0c4000e8005e17000dc00333a85c000e120f8143602890001100028de3605800001d1b83c0012138c41a2a129405c260408c00003c0947c16000000000100144e030d0a82e37098cc00850f87000001484c3c0056835767d0986c000013000129c0c8740000018e82813078f8bc2c000b800000000000000003c40001d0001e0b198007a8417060002c5a8603600090000038000985c00128200010000804c340009400221406502360b800761a170000024070103c2a1c80000080a800642c160006e001500c383d018c0483e000c01a33000641e005d8f87007058b000072e8f4001d1a8000817060000000128003e310f8cc000e06000463e0802c5c310013474170001c0017000305c000a8000400058844c30002985a001f994001700000002400000763b05a00640b0000128000001400021802802270f87814c5008f8002e148787230000e07c3d088305a115d8000e00000507c20188ac4c0402800461551800003d0881c5c001c00028200d82c001f1d0104a1b0308800af3c058588737034442617030462f76800423c1000000341c0200029058cc0030198cc221f1c07c0a00000004600000186e0000198463d181642c0037000441f17000003f100a456004307428151b000481c00004002110834a017000003016158006e3b0006c00100b8d800120007952001b0f80000000180000000302221000380000128e0409e14114000d06038f4000000000284a05c1c321a84800a4160ec0000000e41839000240003000006a0d0480000000b00000351b8003ac81484c242a0c01c5a1b0012c300007800000000080503d160b800e3079301a31002d8002a130701c070000000191d84860000f800723700000001605b642627120f03805028e4201a060780007170b056161489c5e2610a71fa1500000161712800063b4b8001400000002a181287074001900026140013432240f0684200000fc503c178006000168089c0000014382a0505000000703c000d000d074000d8000002080b07c0004200740f000cc5c1413ac05e151097c1a00198d400140124814000581800351c960220019a2c00160103c52000003c108a108002a1e000c0640e1d8000c0010800222e000746814048004221098003204588cc46171302000321580072001683c00720b01c00001c8b47a0d1907046343c8005214270305c09098800c281388c06282f0dc560e000e80039090080037148006c020a8004e210a00000211d00000001f8ec0024000e00000018000c121b8f814180081478270f8001e2d188005e00080001224000545e0c0004062000603c54001d83c0e77138f06c004680054171c0acce110d034d8b03c0000026000640000168ec00001088c000501858560000098623f0a86400531a800183d001e80c0013070003a0b8300040018003e08120001a240880024000904800000005830141701000291a06c2a2d00000402d0688cb60a0c840ec2e000b000005e0001a0012888300d00238540009890008b290a4ac002c800642900000341d180300056120002c001580018180000c780000080001400088002c1b0906808040216c00038e476170609400003d038423e110005c24000d02c0000000102b040205a27138e40000100ec7a27002b0183d1b064502608004a2121b0000009140645800000e800001324c001a0d0a0000a0003c4c281c02c341d000d54c12010c02439080ec1026138781a220b0d400a3000280000068002e0023028260703000000c06000222d098002220000d03c00000384cfd0f86c0032140000881030000000148880c0007b44082600000ee0b1d0000c00038f064ba190004c2a0f8001a0000000000d0b09c4432000b8403c170fc28081ea88243b160c0003c1702c3600140747032000c000000003026140d000120e0a844442e6188822e8120203800000204afd04084002d0000000b5010dc00a1000009235198005400178b8401e2c860001d00010000c1c314622a0c0701005000d4280f1c030782a1880000000a83c0000068bc000008898382e00000262d000e858001a804682f1685c0400000006cd65600000341100024130c0fc58351d0550204198245e3a1d800ba291d000703d1e0e00016070e820351405416060e0045a00090340009058e0866c1a8f8723a0033800252a8596c2706a200000190006c2714234001b1c058782d00004222f12058003c198fc6c00040001c00000002200000341a26078540c38028cc20140004c0632,
  0xcc08088ac00001b838ea3b098681e0e05024001b00074503b0905c76003508c483a1b8585a0d0f0e80000148a574321d00000960c9e83634098a00028000cc781115800000806000000000000722f0a8004c00000006c351e800c2000000000110e8006e3c0000036360003c5c001007c0c8b0a800480005bbd5c0d1e99166001a0002a16000204632188b83a041b8006e1b028000000003f47636168b000340e8644a2f07860302a0006c70001a0ec001b1a800384e068b86c101a8cc30120007800001c0002a0a11000001b0a0b46e18180881800082400a00119ac6c081080c00000d8006000118c0002e048000a140f0301e1b050f4362f000e858232780036321d0006c0f280606800170000000450f4000000038000b000fc3e5917000000d1585400000a828003d000581e23560f07e39310bc1200001cc00220786c2433000603a010b00000000f02c00340b84818010c01c5a0017068140c1619c0021020cc022200000322e078007e2d000c4ce004c8e066130fb4400600b84d1834012b420390689c6012008c800010c8441e2d0c8d8c6001703400440000020353706c52371b8a43e521e0000c0c000c46c2a0407c3e2400048bc0000000000e1602c163e008807e0c048a49e5e0200000070f0d430d8108fc0e2e0c0f400000000426071d8000e00508dc6e00000cc3c00190b84c4e1f808a02a129fc0000028586e001c8a42c00090a8949c34074440000034700e00080160b000b87c3500000007c0004826000003c1a0000000049f0a09444001601000001607c0c2e018040027198f06810110004a00060011e2d168c05600000c8008912038703f2607020000f8005c05038ac40031907c4e001485472170034c2806050b8440c5e8000817188646c1d00060223e018e01620128012411000005809001947a343d8001a0f1e0f8ba360509c3a00000004e0009800003517a410a0c000c800940c0687ab51a044002102000d81b0004c20001700000991a0fc001c10a2c00070680060001b0e400083500054bb0c0012c000b00010151f8000611000b0000007838001f000c0162d0b8800e13128a0500e1b93494000000064320003030000000000180000000301386870150009c00211b8d868001f840543f01860440304890501e0d000001c130b85a0014848f2000b9e47c64128f85e36000ec70be0e0c8567b120bc46001f920380002040262502880000005a787a3c000487002000940000000980017118d0000a14030761b00000541f05000640f1c0000c3406040001800001000e198bc000000188a000128007c245a89c0026038b060543e0bc0009090dc060119019c400170b4001d1d000381b06800000c13a5802000e38c7218000bc0000000940000000340000048003220000040a10170d416000002014012f8d8163f000b41c001700000000004838ba000cc4c13518a05a04000fc321f000c412000f03042117b80026001e00004080501c0023510580000040f8381f000e96e001307c3835020005c27180105c860000000020180000001507c003f0283cc6001e8800010090d86c0c0f8c44c000000016000b8005e3d4d800000a00000009d1b8c85c17140182e001c828540e068700021070ac00110a8000c001b02400000d0ec000011800122d0a00046370d0006a210f8bc5238002dc007a4b0c828250482578000a8648622000fc6414000007600100007a00000cc0e37120a80caf000e86800000014034018003000000e47000000053c3c0380066001380000210a800700f0c0b4003a0b8000000148a40035130044e3b1b8083a1c138b41c00000001635000046a001b8e038113802c5a353e880200000040e02f178141e3d0000044220b2204039000f00015000b01a0c1d8a064940012c9c020c84c5c000005034630c10000b20000040001d8d070001f1c80007158007635282d0001718074203e0703820000b000242500041623b018fc1e1207a2c1e0d0000c4e1b200582831168007c000589c2e180f82c6e7a00000103e1e028b63d1b0e8ca2e0d80018001b800000000000000000001ac311b0902a1c000182e1a000b80018000000000560b85c0e09854142000000182e000fc18001c8000a31150b40021168e83c120b8b83e311a27400340021c9a14000fc2e080300000261288000ae000184c0017870001b0f884002e0a8440429000006c3a020003a001482042791c8e06a3b000c80000000fc0001000d416000389c362e0013c3200000017828000a81c2e048686600008cc003b28898c200060343e11000000038000002e741001c2a01068bc24001b0c020181829c0020040180000000980000328fc0012168306a0800039fe0c158b046211985c002a1700000170086c7400178c000070d0586000160cc40b6110f54815240a80015080080831138b8003d1c8b84a29050c03035000003800478006a000a034243f06a605a000005c0038188e8261b001ac1600160f5d6000017800000002854320009c0004140000024049f85000040000200000000011178182a00142247637510041abc580384800150601800008505e000b8983c060d83c001b180a864160f000006526000901a030380003128d800001b0980000028200002180387c23132b80000128ac581914868d41418800000e1b0581800000c0000000004002f688000032068386036170fc68391907800000d8c97e300007030003c0004000030b4543a0c8681a2c1c2881457000d400320c80000000180036110a0206e001a90030000101400b9000b40028088dc1c00000007e310000076361a800000008874e43e02a480022028a4003c12800003b0d86c585a188f406000b8140033178005c07178080020030ac00000a8100015188807400000017200070001200120c86e2a088fc006a0007c281c0a184421b0000c26806a80026001e0b83e4e0d00054002f864742e2b8f0002a2f0011800440012e000004c5a1e0c84800931d01000000a8cc000b1f80000001400c0020198fc322917248001a00000520a00001fe2a1d88c5c12000580800000e4000e000586a200c8c41e161c0b0244b13a503c1500000001300000001200014004b000844e37160014a9a1f00148000e8b8263e1b8086c05001c45e00042d832370609058020e80000430000000001f894003e188c91a00188005a1c120001074000104c1907800341705000006b000a4582d030087200000786200139305c1d0002c641d05090483300014402a048704a001700000011c8e0000000068003d1f88c52001d8005402160b83c0f070a8a407348d40013040043000080fc000717a2416340009440001208832000000400445c8001e02000204e05188087e1e000cc0000000002ebf1f8bc62060005c2e04078ec622a0000076041c2246a00168005c00003c40000000b85c3c000b890000008c6c0b0006c001d0004c00361c2c45000020a40025108007400090d400122f8c0604a000645a00000ec00371480000171c0a07a267280042281b890560000000360d17000003f02800000019800002e288005e00170d82200000706e13000ec3c000f1280000088600009000347200268002c04008e80032000dc7429050006c801d80000000009c263f18884702e00080520600000203e1a8a0001a1700000201180018001a0203600001643800090b034af1d8004c2d150b830001d8e80010000543e083188844001980000000000c003e1a08c263b060585a000a00060251f03000141a888468d000782e001900018240080000081d0c400211d03000111c0004000000300a1246800162c091dc2a131f0f03825120783a00078f03000368c400260409400001b87432000000000841c0bc1c3809888642a0002472000c8b87c0003ae8502d101b40a00110000000088004a3f1c8045c1922a94e2000000000000a00054000b8e4003b07068000017800303a2400008ef00000080d050b000001388c000d010006a3732800001d0f86d4401088007add198082a25080002c230000104000d040002b298380035000c8640c1e8f0000b0f8780c0b31854160713800003c1a8b400000e0dc14371f0010a3a00000463f1c00000000a81020043b8bc6275000180038070005a2017bcc2e0259048040e0004c4a30198a83e2a020007a0f1983000a90703c000b0d8b84a110b8380033048043e060005c58000c0183800020842a0c000002c000d800007c1a05818161c8ac1606078e474621f0004822000c0002f00800180044104000e04000762d00000760f000000000188dd06200e800000c0000034380000020330e880003f418144015000008620000502a79000006000110c4423b00000842e000000001080d80000000300000150004e190018c2835450983c37129f83e0a028140016148c04a001100000000306c0c001480000250f800340b1d000000010884002516860703a010ec002e00000300f1e00000000006c002014030001a0b000009c000f40003000901a310000050171d800002c038b8702907800100a0000000000003000551380108df018004208000002c001d0085a001b89d3c000f8c40000000380000161f46e0f1204c18141a84c003916800020600000160000008003d000801e29000cc00001c0542c00050a05e070334800291580150343b8003461000005868000000074340117214588e84e690000030051686c382900000004708b840027050984e1b0007418890013c003202894002d2e87000b60000000310000000340008000290006854003f86c0000000180a00048c428000000056001603c4837000c86a001d048200b048007c2c1609c081f0b8000ebe000000036060ec001d080ec4ab20000170270d835d4371b80014000e0c8162a4587c16000420c009f0c03c50231602cb40054069e80c0806c00000880000001180000690d8f5869e2500064000d0e0004700000f800068845c000d8a444000f8000c150181814003a8005816000647c6200074281a1dac47218002b85c00068007233000003a391806c009e598a066000600000000001800030000000391e024540009068009b1c0c828251700002330009c30274f8c048260016000950007400921b8007000080394800168002e21248443600000d01a020000038000c810000004008da00000945c000004068000018c1a00000b0000100001a031150003a000080000531f0d1242d02810d20012800000203800b60009b34be020a0d800000013c0000001e84c2d0007c003c1f0d0160a1f0e0002e000a4640b0024c00022a84c00531300026381b8200000088fc0000018004a2b000e400000c0e4003b00000483709051200c038fc122b0d8000600000b80800130002a19090b000005080074001b0107400000e41a0800008003b0009000ae002505602111484624000007e001b0006c000c0dc5e0e1a0000033000940000060002a800a80060007b00000261a0506400000a434221604c0000078002e20001b0000712000007900001440f158f04476139240e3e000fc7a0b168247617078ec143500040b2007a8000000000d87a0015034700b0c8380007030586a005e048760a168e85c3f500904c280000400280406c002e510906c043400000002480072060c8342a3a0d0f9a8a7128806e00000000000000c400a0128e42a0b000946a00028c862290c0000017178d4fa000c8000003000206a131900060000d0a8702e1d0004a1a068b41a00020b84400000b45c00128000203000a400340a0c058060a0104606111c87618000000a1c088ad242f16000701e000a02eaa0f0b8000d0e8005200330b83a0040010000d000d0002800000ca2e0f038503f1c80024250009c100e03a2c4a28000c97a0c1e0b8320300000323f158000000018bc602b100a81c601283d5016000005a004f0014600258e400ba1b02840000c00038401b0b8762e00824001717058581b090f00a000009096000000052020004890320700034171388c4c00070fc00081c000003137888743e108b002041b93876031c9ac000c0c0e0002b188d0200e07868340000000003503000780b000d0684d099bc04341aa3c7c00068005e040009124351b240461a110fc62005e80012000f0300038003dd043a1289c00003a87c4200178007228000180000298ec302e240e4003e17000323455a08002c120286a200100c643a0e8947632170a0003b14000ca18088c83009100005a361686046300e8e0002e000d868251c0004e000a8006213170110606001703200131ec0030330f8000011824481f1a86c44a416058000e0e07c0438190900000098585220170003419002ac122b040942e1200038061c1b0f86e370a0002a37010cc7e000c0002c1b190287600420002e0c1c000000e0001c0000000846800000001a001d030dc1200000560c158000005080d4002c0b01c4e01648e46209000d8001a198003200002643a610000024330000000000000000000005844560601c003b15801342a12094502d060dc1800000986e3e,
  [
    [(unpack 7 0xa69ad9edae9ad9,[.ray 9 13]), (unpack 7 0xa6eade9da9eade,[])],
    [(unpack 7 0x5695a9baefaefb,[.ray 11 14]), (unpack 7 0x5695a9bfeaabfe,[])],
    [(unpack 7 0xa6eadeefaeedfe,[.ray 13 14]), (unpack 7 0xa6efdeeafeedae,[])],
    [(unpack 7 0x408498a6d99a89,[.short [10,0,1,7]]), (unpack 7 0x4084a6efdeeafe,[])],
    [(unpack 7 0x105195a6d99a59,[.short [10,0,1,7]]), (unpack 7 0x1051a6efdeeafe,[])],
    [(unpack 7 0x405495a6d99a59,[.short [10,0,1,7]]), (unpack 7 0x4054a6efdeeafe,[])],
    [(unpack 7 0xa6ba7bbfabb7fb,[.ray 7 11]), (unpack 7 0xa6bf7bbafbb7ab,[])],
    [(unpack 7 0x76b7abbf7bbafb,[.ray 10 11]), (unpack 7 0x76bfabb7fbba7b,[])],
    [(unpack 7 0x10517665a66756,[.short [10,0,1,7]]), (unpack 7 0x105176bfabb7fb,[])],
    [(unpack 7 0x40547665a66756,[.short [10,0,1,7]]), (unpack 7 0x405476bfabb7fb,[])],
    [(unpack 7 0x10217662a66726,[.short [10,0,1,7]]), (unpack 7 0x102176bfabb7fb,[])],
    [(unpack 7 0x40568498a96a95,[.ray 5 10]), (unpack 7 0x40849859a6659a,[])],
    [(unpack 7 0x1051a665766a56,[.short [10,0,1,7]]), (unpack 7 0x1051a6bf7bbafb,[])],
    [(unpack 7 0x4054a665766a56,[.short [10,0,1,7]]), (unpack 7 0x4054a6bf7bbafb,[])],
    [(unpack 7 0x1021a662766a26,[.short [10,0,1,7]]), (unpack 7 0x1021a6bf7bbafb,[])],
    [(unpack 7 0x4054a69a894895,[.ray 5 8]), (unpack 7 0x4084a69a594598,[])],
    [(unpack 7 0x1056455165a69a,[.model [13] [] true 9]), (unpack 7 0x10a69a59455195,[])],
    [(unpack 7 0x4056155465a69a,[.model [13] [] false 1]), (unpack 7 0x40a69a59155495,[])],
    [(unpack 7 0x10a69a59450451,[.ray 1 4]), (unpack 7 0x40a69a59150154,[])],
    [(unpack 7 0x40549589485495,[.ray 5 8]), (unpack 7 0x40849859458498,[])],
    [(unpack 7 0x26124051955415,[.model [13] [] true 5]), (unpack 7 0x40569554652612,[])],
    [(unpack 7 0x40541556458498,[.model [13] [true,false,true,false,true,false,true] false 11]), (unpack 7 0x40849859155695,[])],
    [(unpack 7 0x56458498594584,[.ray 4 8]), (unpack 7 0x56958948549589,[])],
    [(unpack 7 0x10514584985915,[.model [13] [true,false,true,false,true,false,true] true 9]), (unpack 7 0x10564584985965,[])],
    [(unpack 7 0x40549556455965,[.ray 5 9]), (unpack 7 0x40569554655945,[])],
    [(unpack 7 0x10519556155965,[.ray 5 9]), (unpack 7 0x10569551655915,[])],
    [(unpack 7 0x10519589485415,[.model [13] [true,false,true,false,true,false,true] false 3]), (unpack 7 0x10569589485465,[])],
    [(unpack 7 0x40568445044854,[.ray 4 8]), (unpack 7 0x56458440544804,[])],
    [(unpack 7 0x40541556455165,[.ray 1 5]), (unpack 7 0x40561554655145,[])],
    [(unpack 7 0x10514556155465,[.ray 4 5]), (unpack 7 0x10564551655415,[])],
    [(unpack 7 0x10213226122362,[.ray 2 3]), (unpack 7 0x10263221622312,[])],
    [(unpack 7 0x10265112011521,[.ray 1 5]), (unpack 7 0x26125110211501,[])],
    [(unpack 7 0x10215615011251,[.ray 1 2]), (unpack 7 0x56152110511201,[])],
    [(unpack 7 0x5695a9bfeaab9a,[.model [12] [false,true,false,true] false 4]), (unpack 7 0xa6bfeaab6a5695,[])],
    [(unpack 7 0xa69abfd9edae6a,[.model [13] [false,true,false,true] true 3]), (unpack 7 0xbfab9ad9edaeba,[])],
    [(unpack 7 0xa6bfeaab6aaeba,[.ray 10 14]), (unpack 7 0xbfabeaa6baae6a,[])],
    [(unpack 7 0xa6bfeade9da96a,[.model [13] [false,true,false,true] false 9]), (unpack 7 0xbfabeade9da9ba,[])],
    [(unpack 7 0x10217662a667bf,[.short [9,1,1,7]]), (unpack 7 0x10217662bfabb7,[])],
    [(unpack 7 0x10213273a667bf,[.short [9,3,9,7]]), (unpack 7 0x10213273bfabb7,[])],
    [(unpack 7 0x10517665a667bf,[.short [9,1,1,7]]), (unpack 7 0x10517665bfabb7,[])],
    [(unpack 7 0x40547665a667bf,[.short [9,1,1,7]]), (unpack 7 0x40547665bfabb7,[])],
    [(unpack 7 0x1021a662766abf,[.short [9,1,1,7]]), (unpack 7 0x1021a662bf7bba,[])],
    [(unpack 7 0x1051a665766abf,[.short [9,1,1,7]]), (unpack 7 0x1051a665bf7bba,[])],
    [(unpack 7 0x4054a665766abf,[.short [9,1,1,7]]), (unpack 7 0x4054a665bf7bba,[])],
    [(unpack 7 0x10517695a96abf,[.short [9,3,9,7]]), (unpack 7 0x105195a9bf7bba,[])],
    [(unpack 7 0x40547695a96abf,[.short [9,3,9,7]]), (unpack 7 0x405495a9bf7bba,[])],
    [(unpack 7 0x40768498a96abf,[.short [9,3,9,7]]), (unpack 7 0x408498a9bf7bba,[])],
    [(unpack 7 0xa69abfab6aa9ba,[.ray 9 10]), (unpack 7 0xbfab9aa6baa96a,[])],
    [(unpack 7 0x7637bf7b6773b7,[.ray 3 7]), (unpack 7 0xbf7b3776b77367,[])],
    [(unpack 7 0x1026511201bf7b,[.short [4,7,0,7]]), (unpack 7 0x26bf7b67566276,[])],
    [(unpack 7 0x1021561501bf7b,[.short [4,7,0,7]]), (unpack 7 0x56bf7b67266576,[])],
    [(unpack 7 0x10265112bf7b67,[.short [11,0,0,7]]), (unpack 7 0x1026bf7b675662,[])],
    [(unpack 7 0x1051bf7b372312,[.short [11,1,8,7]]), (unpack 7 0x1056bf7b372362,[])],
    [(unpack 7 0x10215615bf7b67,[.short [11,0,0,7]]), (unpack 7 0x1056bf7b672665,[])],
    [(unpack 7 0x4056844504bfab,[.short [4,7,0,7]]), (unpack 7 0x56bfab9a8995a9,[])],
    [(unpack 7 0x1026511201bfab,[.short [4,7,0,7]]), (unpack 7 0x26bfab6a5662a6,[])],
    [(unpack 7 0x1021561501bfab,[.short [4,7,0,7]]), (unpack 7 0x56bfab6a2665a6,[])],
    [(unpack 7 0x10265112bfab6a,[.short [11,0,0,7]]), (unpack 7 0x1026bfab6a5662,[])],
    [(unpack 7 0x40568498bfab6a,[.short [9,3,6,2]]), (unpack 7 0x40849859bfab9a,[])],
    [(unpack 7 0x10215615bfab6a,[.short [11,0,0,7]]), (unpack 7 0x1056bfab6a2665,[])],
    [(unpack 7 0x40568445bfab9a,[.short [11,0,0,7]]), (unpack 7 0x4056bfab9a8995,[])],
    [(unpack 7 0x1021bfab9a5915,[.short [11,1,8,7]]), (unpack 7 0x1026bfab9a5965,[])],
    [(unpack 7 0x105195a6d99aef,[.short [9,0,2,7]]), (unpack 7 0x105195a6efdeea,[])],
    [(unpack 7 0x405495a6d99aef,[.short [9,0,2,7]]), (unpack 7 0x405495a6efdeea,[])],
    [(unpack 7 0x408498a6d99aef,[.short [9,0,2,7]]), (unpack 7 0x408498a6efdeea,[])],
    [(unpack 7 0x5695a9efde9dea,[.ray 10 13]), (unpack 7 0x5695d9efae9aed,[])],
    [(unpack 7 0xa6baefae6aabea,[.ray 10 11]), (unpack 7 0xefaebaa6eaab6a,[])],
    [(unpack 7 0xa69aefae6aa9ea,[.ray 9 10]), (unpack 7 0xefae9aa6eaa96a,[])],
    [(unpack 7 0xefae9ad9edae9a,[.ray 9 10]), (unpack 7 0xefde9da9eade9d,[])],
    [(unpack 7 0x76b7ab9aefaeba,[.model [11] [true,false,true] true 3]), (unpack 7 0xa69aefae6a76b7,[])],
    [(unpack 7 0x4056844504efae,[.short [4,7,0,7]]), (unpack 7 0x56efae9a8995a9,[])],
    [(unpack 7 0x1026511201efae,[.short [4,7,0,7]]), (unpack 7 0x26efae6a5662a6,[])],
    [(unpack 7 0x1021561501efae,[.short [4,7,0,7]]), (unpack 7 0x56efae6a2665a6,[])],
    [(unpack 7 0x10265112efae6a,[.short [11,0,0,7]]), (unpack 7 0x1026efae6a5662,[])],
    [(unpack 7 0x40568498efae6a,[.short [9,3,6,2]]), (unpack 7 0x40849859efae9a,[])],
    [(unpack 7 0x10215615efae6a,[.short [11,0,0,7]]), (unpack 7 0x1056efae6a2665,[])],
    [(unpack 7 0x40568445efae9a,[.short [11,0,0,7]]), (unpack 7 0x4056efae9a8995,[])],
    [(unpack 7 0x1021efae9a5915,[.short [11,1,8,7]]), (unpack 7 0x1026efae9a5965,[])],
    [(unpack 7 0x5695a9baefae9a,[.model [11] [false,true,false,true] true 5]), (unpack 7 0xa6baefae6a5695,[])],
    [(unpack 7 0x4056844504efde,[.short [4,7,0,7]]), (unpack 7 0x56efde9d8995d9,[])],
    [(unpack 7 0xefaebaa6eade9d,[.model [13] [false,true,false,true] false 11]), (unpack 7 0xefde9da9baa69a,[])],
    [(unpack 7 0x1051a665efde9d,[.short [11,1,8,0]]), (unpack 7 0x1051efde9da995,[])],
    [(unpack 7 0x4054a665efde9d,[.short [11,1,8,0]]), (unpack 7 0x4054efde9da995,[])],
    [(unpack 7 0x56efde9da96a95,[.ray 5 10]), (unpack 7 0xa6efde9d59659a,[])],
    [(unpack 7 0x40568445efde9d,[.short [11,0,0,7]]), (unpack 7 0x4056efde9d8995,[])],
    [(unpack 7 0x1021efde9d5915,[.short [11,1,8,7]]), (unpack 7 0x1026efde9d5965,[])]]⟩

def page1 : Sheet := ⟨1562,4195253108113628380,10029383698218403879,13792077910268220026,
  0x38120a0d864003002400000d8a8003b0707c762a000383c09000647c0300080944c1008c00000702800341b8b41a00000005c301d0b400000201446340f090623f0c8002e1700090360003864760c190c800310201400200d0546e001c0f40000001ac56180314c5c22020000004110005222058e8403d1580000001a8007848000204635000804420181bc582d0f840540f37800480e000687e2e00034481d179cc78190d1101827218246c000001c122f078d82e7e0000034641f0004c16000105c1b101f464000603048001b8c82a47090004e12000fc0000000f46e1a0f89402121f0ac5a10080cc00231c864000500000fe0e000e02a2e058003621128005000121382e5100000680000044e200078b83a001700000000d0007e693980074000a0a000070000042260d0800000150e05a331980018560000876001a0ac78031f8005a32120dc280206800663c080000c3b0901c00001787c000d10974be001e810002f2f81054330480018000782c08001c8340000180b0ea000f1f42e19000ece4140001c72001f0ec12000309434751c000080e310000c110a8706e09000381e260902c5a331400cea03001ccb23d1b8807c003d8045231000f86e230c8006623030780016158e03a030f05800020109ca8001c8ac4a381d0644e32050046c4a0905026001c09036001c800182c170dc00280f824121e0581c001c2b0f40a1100020522d0005c3e1c140c8623d250a40c02000005a321b8145e000903c1c1b000003a3a0d000527a1781c00171e08c0000000ac003c32920ae1e148644800170840034238587e200b8f000390b00000001e8386e1d00800f200188002e000a8787c270307c023b0b80000221c0ec640b168880000130380e3400000563a198001c151c04854000202800282f08420281c88052300003c5c2c170e80015048b47800168a85808001f800001480000000c0204a231e000001c150b000000000000320000000180b87018000c09c003c1d8480005000180a35000bc32051d8003000138145c2a001940235170945c000003474001a84c9c071c8ec5c200005c00600000872363604c2e0b1b06cee00050a47611140002600210406a390d9e0002f068a0fa0010824ee0c128006e23179087228060b86a1b0a070002f108a05421200f80e03040004817000b4542d0006c700d160001400000b8303d130700000030942e0a16800002e0e8dc001c0c024ee251f0bc48250c8e0300004844003b118fc000000000001d000000000168087000140fc06270f0183a000c0d44c00198d00200170a8102c02000002e0e8f80837029447000010000c080d000921511800763b0d8000035000004a00000e0260500030643f17024fa00001c43400000f0223b08000240c12040440d23800000d0f0280a041e058000004914241205800760000000000e05800000018148660000028380000118044d178dc70000401000001d000002c0680402721c030380000000282e028ac002a308ec0004100004835000c01018020d00a0f0d134083e000c00034000f44c12000003c2f1d9cc786901800662d038743e1705030083d079842a7d1b0886211000c0063e01800686037094000000000002a098007835000e800180e8680000000c46020100e80000068002c00000700e2c069f062290d0e8403e198846e000605000162e058ee2d2e0cc0e3d068000c1a0d83000240389800000380000210a0e86c35138802e0203820aa3a2400040260000036223506c1e00000009e370003cf4000d820761a0308c00391a06c7c0b0000000213c8f80000150c42600000fc56000091864001f8a8582e2d02c663804078b21f3a80c000b0d95400320b0403e30299a054061b800540e1d8dc0e00168900c1721800003e1c0b47a2d1b8002633188b802001c8e8563a19070481e1082caa3a05800660f05000003617174761d188f46a170b89c3e00000500056088140000090e0000000000001c000d000001580056000285024000005c72001a8f8001d1986c4c0e000004e06000380007388ec00081608800110581000321c0006e001e80000000d8443e00000800000058006c390a0000017170002a0000030be0c000041c2c3f824000009800443e0408c12321687c460d110040009038b84a00170f4721a080c40014148005a12000f000390f8b8000e000dc4a151480400050000000000003000390004078020d84c240e1b8000e57000003a361b8f01e06140001868000e018270b17870021290c003a020dc001a0702c2608010ec3e2c040884e371c800002e0005834320d8100c20040002c2f00000522c03088143f101f0fa24001dc043e120f400120380000001a8cc223d1209400001d0800200000dc580b078000017160004c2d1a094001c059887800179f8d80700000240018000201d1e0000004040702a04170006c00180003a10,
  0x221b10048563e0b09c080000000002f0180c001d1f8b8001a1a800000d158001419170b8023b06800001b361e400090283000250b00036030c924001c0000000001d0840420008006a311980c007b1c81c2a761989c0035000800000020004e000200028000f0305a3b0001c0032000dc4a001c0003c2e000bc3e18190c832001583c2e00170dc0e00008005200010a42213000501601000b87a2f0a1fc5c001b80000090a0705411100f076280009400191403c006f290dc002e0c000003c1f020003b1b80ca60318038001a1d810003d1404c0600180c85c3e14884001c030b0dc110783416031888820190219c2c04000fc0010000d8521206800740001198122d0805c00351a8000000380007a350b88c2c4d10820a0190007000001a800002e0a86800230580072260a8f8203c0f0000c01120006c2c0a8f06c181384400000b8dc003c0000028261103c127a000003a101f80012000d02c742c049e45e10078003e00001d470001004c3e12000005e69000808e003613c54220587c18001c884165519800340200000101e1183c002b0a000663f000203e00000b828240a8cc3e00000f4f200080000000000580028140000064000bc12000981c260035054047f148c086070009c36131a80c000a00010000f030ec2e311406402041b80068000d85c322b1687850000b8b800121880000001686c2815080000006068f076080480c00001f0004c33178f000481f064661b160e40c08000008000000a4003b150ec68000011c741d050bc762e080940031068444e32140980218008f400111c0b8003700000220a000fc000f169b00000010b00a2418928441e080081c00260000055000945e34278d044311e0005208000000018000ec003302044002e0801c4a2e07014000c00010003b100000425000e4241e2280000001280000221500000001d00c0e090000010273d8004c140000034000c0b06200038e824090a8ccda1c048b87e001c04c000c1f02c306c180000011000004009001387259140b8062616000440e030502e001680076080002c6a4a0484800010e8007c150000076001d80000100000c4856210c00000190b0562a150000000150001a00031a43c3d220882e3d000880020150486621140003800040bc22132b8a42a00048006c260d8100c1e1380008000305000001b91c080009900b4761c88400001c82800273c9a000320a83000281695000120f814663b090382c000003000000b04c0031001bc6200250dc0a390903c6036380185a000000000270008c00000002c5c20000d800000d8001e072b82400260704814071780000130007400000f8c8002b00000563f0c8007232198581e0a128004231008009852000c8000016910003b171f80e15230380e000005c003b00000000907800661a000640a0017044002d059d058310d0bc000c000781400000fc002c000003a341c8000000000b830290f8f00000000007a2a0000082171c93000000c868620d0000046220b800802900078120d0b0000c360c0386e000c8c40016028d45c2c0400800370000018050d0004a0a0c8904617000006e001586c00601200004321e0b4003601800000a000dc022e00124000c068b446000a0bc000d148584000000b00a34000ec0075168ec00001c82800160a0a84a000008400001b0000004050c000001c8345c3d0d8344a0f0d0e4702c0605c00123f0d81000331dc002b0001c5a00070005800100a400600f0c47400150c052301a000002a0e090ca0014000005d0c8704c0f1d00022001c8005225000002038160e43426000447e00001f85a24000e8e61a0000068362e8686a0e100005000000e000240d0000000000a41c2f00068360b080005600038001e211d8004e1d1b05c5e241e080341e001a000170706c4c001b16c002a0b0b8001f0d800183d378a41a461000000001b880460005800e60c1f8700000140bc6c380009056350605c2c0b35800cc250b038622f000e0140f1d9c8602c1805c0019140802a37010006c11170006c00000384400128a04468090e074100004c460e0905c00291400074001102c5836000340000378444600008a8720000004161e058d0cc2f0007010210a8a47400000683c000d074a422150005460170ac0c00070007e00000005400078d00007159f806281b8b8161e0b8003e16001587421178944c060b8784013000945000000306217040a82800000e842060000000001e000003d000001e060000000321f054641214080003b0007c1a0a0d844642d001f86e5a068381c32098805c0001800440011084a0171a800002e1389c56042e98c380000094000d140cc661c000682a39130dc5c221688800120c9e4682d0c80000260d0c048183d000423f030ecda00000004a00000e8482d028583617378ec1c0b190c40028160d00053170c4940a00080183c1506000030004c1019,
  0x1a0011000723b0d8000a1f00088102d081ac002316820440000034a229000280000000000000150007619308103826000d4343e0000002361d8300000000647c2c0002c00001a8085436020d0703a3d848300003928003a0b0501c640003404290f0b8a6221c8c4640b1a0f81e15000003c02178001038188bc400023000262f1c8001422018f8ca181183c340600000042c00000005c058f88a130005c7232178603a0000000340513800004c168800011090141a001e0680000000ac1a00050a40025000002a4e18864003b088507800049100035000887c2e000045a001e0d800000207000001d0dc002d1f8e0000000000423207000001e170bc0000010b4280001960540f000b0243c1490c320004808221e110005200008c0001d149304a00000981a15000603c0f3a8000025000c45c2e058d0001e00078582e1f8d0446c1c8bc04200d8000011168f44a0a318584423360008a18040585e66001ec1c00000003a00000086200030a0260f0b0f87e001c800620e018440032000d4066e0f000361d0482858001e8d01e0016880003b0001c5a52000201616020985c27140003a3c1f824e800000ec3400200307e000e8c80e00338e85e3d0000012040c800c8000783c36271a03844001209c9a3c0816c5c001880060020b89800040e0d002001f0007838150507427138a8301800008640810864001a058b004173686000000d8e8620a0b0004e1e1a0d840251e000501f038002834000782227040e000000f0007c021e800000018810641600000021d108dc1e2f020006c29168244c1700060082100000142d1702800031d8ac782d0180000001e8d04c001f0000015001f07a3117024521b008b800370f8b02402000742e3a0a8004c00068d400091b97458381b0a85033000481802000c898003207c1e0000808002e018580000280941800110006e3b1d0b42e1f040f0002d120d80a000888c00000e86000001d8a8fa391207c7a00150283600068005016000e40c000c058763e1702400190000032370001c00341b0783631000d072000003c66000b05ca82939800380a148f0442f29854002a0013800003a8003a3e00000140017800665707000160007000003c0c9ec0216180006000340986e550f1e8003f000e8520e110d45a3215810322d121a8564800800542e0000c002d000cc5600000004c260d0606600170841a35001242c391200000511e8342802000dc123100040e412070fc2204088546a0000038622801000d825000bc223b1485c58000b0cc00000c00000093608c4a361383400001f8003019008a468000000050001d8b400001a0dc3637178007800158245a090b8f42a3500000b22c18000003a148b05a00000a800171c05400160f0b43a2d150b478201f198001f0580000733b0340000000000036111c0262009000003d00000301b1200868251900042001d8a8000400000002a0b15020201694400130f03468001e06c00000f8e800191a000742c001f84407068006000000bc00001e0000035000f0002d191b43c2811000ca00000ec680b000fc666200050782f398402200220f00057030181003098003e17000002e00000643a001a800000800000002d00000462a0e0a8a6793d800ba000a800000000084ce00048847a1b000005a00000d0782a1681c781900074223b00024281800000000019800606e1d180006616800480000000002b1d8b8001d000a846020b0ac3a3402080320000000000f048a0483900004282700088744216038420a0a8e0c002000d070000005c1c2e000900e3b00068003c1f0ac000012000340017018323818000c2000008c48652d888001a058e80c0a0d800741e19000740e1e8d47c05119c86c7502890742d138cc04001694c3a381c0145a000009002000c880781500000020b00054000b000007a00150187a381c800440010000422200000540000000000006000007612800063e090884c0f00000003b028003a0f0002c3c2f0400000091400012000a8b41a000b0cc70000005c8e000d0ac000019800261e198a036312285c422712000000f1e0e03e14000000000000000000348a84e00170440009000fc5020040c43c00000d4240715874380010828361d1800000241a8b4c80c188004e361c0787e000f0fc60391400000250b8883a08000485235060e0022806800703c000000012170b4003f000005a00120006c3c180c800251a8f0ae17050e0082b0680000330c9700021120003e24188b4140004000380c0e0d87e000c0146000000f000261402400360a80000271204c000f000a86c2e2f0b80030288c07e0429000463b020d8365d000c86e0b000008a3b1280838010604c581a1a8f4480000064001b1c8007204008004603000b82a1a0000000092402c626700000003b000d40000058101206001045227188a01e0c17000001e3580032000f8004201,
  [
    [(unpack 6 0x76b7abbfeafe,[.ray 10 14]), (unpack 6 0x76b7efaefbba,[])],
    [(unpack 6 0x76b7ab6a76b7,[.ray 7 10]), (unpack 6 0xa6ba7b67a6ba,[])],
    [(unpack 6 0x10519556a995,[.ray 9 10]), (unpack 6 0x1051a6659aa6,[])],
    [(unpack 6 0x40549556a995,[.ray 9 10]), (unpack 6 0x4054a6659aa6,[])],
    [(unpack 6 0x5695a96a5695,[.ray 5 9]), (unpack 6 0xa69a5965a69a,[])],
    [(unpack 6 0x10519556a96a,[.ray 9 10]), (unpack 6 0x1051a6659a59,[])],
    [(unpack 6 0x40549556a96a,[.ray 9 10]), (unpack 6 0x4054a6659a59,[])],
    [(unpack 6 0x405684459884,[.ray 8 9]), (unpack 6 0x405695548995,[])],
    [(unpack 6 0x105195561501,[.model [] [] false 5,.short [5,5,3],.short [5,5,3]]), (unpack 6 0x405495564504,[.short [5,5,3],.short [5,5,3]]), (unpack 6 0xbfab9aa6bafb,[.model [] [false,true,false,true] false 11]), (unpack 6 0xefae9aa6eafe,[])],
    [(unpack 6 0x405684459859,[.ray 8 9]), (unpack 6 0x405695548948,[])],
    [(unpack 6 0x102132267332,[.ray 3 7]), (unpack 6 0x102176376276,[])],
    [(unpack 6 0x263273672632,[.ray 2 3]), (unpack 6 0x763723627637,[])],
    [(unpack 6 0x102132267367,[.ray 3 7]), (unpack 6 0x102176376223,[])],
    [(unpack 6 0x105145041051,[.ray 1 4]), (unpack 6 0x405415014054,[])],
    [(unpack 6 0x261240546551,[.ray 1 2]), (unpack 6 0x405415215662,[])],
    [(unpack 6 0x261251652612,[.ray 1 2]), (unpack 6 0x561521625615,[])],
    [(unpack 6 0x261240546526,[.ray 1 2]), (unpack 6 0x405415215615,[])],
    [(unpack 6 0x261240015440,[.ray 4 5]), (unpack 6 0x261251104551,[])],
    [(unpack 6 0x261240015415,[.ray 4 5]), (unpack 6 0x261251104504,[])],
    [(unpack 6 0x102132261201,[.short [5,5,3]]), (unpack 6 0xbf7b3776b7fb,[])],
    [(unpack 6 0x76b7abbfeaab,[.ray 10 14]), (unpack 6 0x76b7efaefbef,[])],
    [(unpack 6 0xbfabeafebfab,[.ray 10 11]), (unpack 6 0xefaebafbefae,[])],
    [(unpack 6 0x4054955645bf,[.short [10,0,3]]), (unpack 6 0x40bfab9aa6ba,[])],
    [(unpack 6 0x1051955615bf,[.short [10,0,3]]), (unpack 6 0x10bfab9aa6ba,[])],
    [(unpack 6 0x1021322612bf,[.short [10,0,3]]), (unpack 6 0x10bf7b3776b7,[])],
    [(unpack 6 0x2632bf7b6773,[.ray 2 3]), (unpack 6 0xbf7b37237662,[])],
    [(unpack 6 0x10213226bf7b,[.short [9,1,6]]), (unpack 6 0x1021bf7b3776,[])],
    [(unpack 6 0x2632bf7b6726,[.ray 2 3]), (unpack 6 0xbf7b37237637,[])],
    [(unpack 6 0x10519556bfab,[.short [9,1,6]]), (unpack 6 0x1051bfab9aa6,[])],
    [(unpack 6 0x40549556bfab,[.short [9,1,6]]), (unpack 6 0x4054bfab9aa6,[])],
    [(unpack 6 0x5695bfab6aa9,[.ray 5 9]), (unpack 6 0xbfab9a59a665,[])],
    [(unpack 6 0x5695bfab6a56,[.ray 5 9]), (unpack 6 0xbfab9a59a69a,[])],
    [(unpack 6 0xa69ad9efaeed,[.ray 9 13]), (unpack 6 0xa6efde9deaa9,[])],
    [(unpack 6 0x4054955645ef,[.short [10,0,3]]), (unpack 6 0x40efae9aa6ea,[])],
    [(unpack 6 0x1051955615ef,[.short [10,0,3]]), (unpack 6 0x10efae9aa6ea,[])],
    [(unpack 6 0xa69ad9efae9a,[.ray 9 13]), (unpack 6 0xa6efde9deade,[])],
    [(unpack 6 0x76b7efae6a76,[.ray 7 11]), (unpack 6 0xefaeba7ba6ba,[])],
    [(unpack 6 0x76b7efae6aab,[.ray 7 11]), (unpack 6 0xefaeba7ba667,[])],
    [(unpack 6 0x10519556efae,[.short [9,1,6]]), (unpack 6 0x1051efae9aa6,[])],
    [(unpack 6 0x40549556efae,[.short [9,1,6]]), (unpack 6 0x4054efae9aa6,[])],
    [(unpack 6 0x5695efae6aa9,[.ray 5 9]), (unpack 6 0xefae9a59a665,[])],
    [(unpack 6 0x5695efae6a56,[.ray 5 9]), (unpack 6 0xefae9a59a69a,[])]]⟩

def page2 : Sheet := ⟨535,17184540936267145663,14309567126479352682,4727263158274065611,
  0x5c00000789476000c0484a0006000000000074001b140804c1f358001800000006a231e084000c1080818160f88c5e003686016000d81c343e0e800420a000187a070a0006e10018007c001092c542d020fc5237000001e00090000000108fc6e031b0e45c001f8a4641e13864122b0004840291c0006e110480058001d8004e00090f81a280002c00371d8005c1d000b0282e1f80000000e0587e0009098060c1b09c4000108580015000007634158701a1404800540012800521f058287c1c0588c00001a80cae131381404000e06476022a0003c001b8000023130645a001e80000000400c3e181589c28000d854020013800502d0d0407200148bc523d128783200148705c00000f4122b000000000208d06e151f094000b1b8600000130780030020007a001f094001002824060e000b42618000244c36000100c1f040fc1809160304221000a814230080024160009c001a1b82c0e24058b048171e00000261483846000f0481c33168c038380008000371584476090000000051d00050241d00064000c0b00000170840c0a0003c4e081b0c83a3519800423e00000460e0d0bc042d000242623048ac4600150b8400000078622f0d878003e180347e00100f80000028d4762e0b0142c2e068c034391600000001e05034050002c2c001e89c0007000540000058e42c701d8fc5c3b10850000e000005c00070ac1408000b400012e890760207064082d1315c0014001e400000e9602833068c078001b800121609084000000020023d0b8b4722215020000e000b44c2a000000e31000ac54201d0002000000004222258dc420015800000010888000b,
  0x503c08000182c000d0fc0038048000010170d84a0007800483e000d8000f1100008231d06c001e148bc0021000e4302e1200040000502c5025000a810000001032300e8ac586b1a83c002b0700002000d890001900000683c1f80000000b8480012000c870380b05c5a3f0000050061b000001000000202b1d0b84201048dc32001b09000120003c04071480c0400020240000000ec0e0d00000360000000721d060605020050e87c321e86054003a8001a0012818303c1c8e064000a0786428178bc7608150bc0011000b81e001a00400001286c74381a8643e30148500020150685c2b1f840021f178001a290e00000130000066120207c0035000001402000cc26000803c7800000004e0037000741c060002e210000008000887cd41c118004a001f8000001038005830048d800000b0cc74001d858143a138ec341307878002100098140e080005a00110008634000003200060546a4c168004000000e84e301717c003e0406c0026140f4000c1008c5230000f800001207c0015100dc002d00018dc000600064000004410490b0441c00170000017030a07a0000000000000078183b078281832000bc00221582428001a9941c191989c2e05018dc7800070a45a1f1a84004001b8985c00128000a001a0180000070f40016178a8762d040142a001f8f4001f19800341d1d8403a13060b8640c0008c820003000461b01800622d001cc383300000283b1d0002017000a8003300000263f000dc5e000300046250001800001b0800020098000010118d0142e1383c58001b9345c0a110345a001883c1e370000c321d0f00072000b82018001c8c80028,
  0x2022301e00000080c0002e001a0780a00030646c0b000c0640000054400d118e44e0702044722a198a86800190d02c23190d4de00110002c3300018680d110003234000100c26000e424210000064061c800003c1a094021f1f0e02c000b0e00c380001052290c0000033000000207068947c231a044540d0f0bc0200160005c0008884322c000c00011138003c301b0186c00388000e0e0888400000b0001e00170100018140001a2e170000c00058902e040000076190e0040800000004c3c190001c00000004c001c07416000000000131f8204e1a038d00000000000c1310000601400000001c0003010000904c4e3a04800002e0e0382218038b80013000002608000c0200b1f04440121e000281c0d8006c180b8200e0000000082d1a0c400360b00000001a00026000001400000f0001403000d05a1500074180008054600d1401c5a12120746e000c83c341503024003d180005027001c4220f0206c4801118001a060f0305c3c000706c1b000000024138005a001284c140a1d80076240000060110c0fc723900000020d0a800000d040dc341c00000122d1b8007c211d000003c000680000001f8463f1b8ac2a6d1802c7400018d462000c8b00003000007600028003c3409860702e1480c5e230b000740005000001b1a80000001900016371d0d4003a000002a41090e02c12040244826000b800070000002130d8a87417000005a001d0f81a00000ec002600040740d000e8460000090722e0e1506e05060d01a1b0780058001d8e00c250e000003500000741009800001611000200c0009000151d0e0003100800283b100745a101f0006000,
  [
    [(unpack 5 0xa6baefaefb,[.ray 11 14]), (unpack 5 0xa6bfeaabfe,[])],
    [(unpack 5 0x1021561562,[.ray 2 5]), (unpack 5 0x1026511265,[])],
    [(unpack 5 0x1056450451,[.ray 1 4]), (unpack 5 0x4056150154,[])],
    [(unpack 5 0x76bfab6ab7,[.ray 7 10]), (unpack 5 0xa6bf7b67ba,[])]]⟩

def pages := [page0,page1,page2]

theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel

def beginNode : Node := ⟨depth,seed,holes,allMask,[]⟩
def n0 : Node := ⟨5,0xbedc7a9800543210,0xc1,0xf888fcc0f980f080,unpack 2 0xbf7b⟩
def n1 : Node := ⟨5,0xbedca09870543210,0x441,0xfcc0fe00f400fc00,unpack 2 0xbfab⟩
def n2 : Node := ⟨5,0xbedc0a9872543010,0x805,0xf880fc00f8007800,unpack 2 0x26bf⟩
def n3 : Node := ⟨5,0xe0dcba9872543010,0x4005,0xcc00e0004000c000,unpack 2 0x26ef⟩
def n4 : Node := ⟨5,0xedcba9872543100,0x8003,0xfffefffffffafffe,unpack 2 0x2612⟩
def n5 : Node := ⟨5,0xedcba9872540310,0x8009,0xfffcfffafffcfffc,unpack 2 0x2632⟩
def n6 : Node := ⟨5,0xedcba9872503014,0x8014,0xfff0fff9fff3ffbf,unpack 2 0x2640⟩
def n7 : Node := ⟨5,0xeadcb09870543210,0x441,0xcc40e600cc008400,unpack 2 0xefae⟩
def n8 : Node := ⟨5,0xed0cba9870543210,0x2041,0xe600f000a000e000,unpack 2 0xefde⟩
def n9 : Node := ⟨5,0xbedc0a9875043210,0x821,0xf880fc00f8007800,unpack 2 0x56bf⟩
def n10 : Node := ⟨5,0xedcba9875143200,0x8003,0xffe6fff3ffe6ffc2,unpack 2 0x5615⟩
def n11 : Node := ⟨5,0xe0dcba9875043210,0x4021,0xcc00e0004000c000,unpack 2 0x56ef⟩
def n12 : Node := ⟨5,0xedcba9875403210,0x8011,0xfff3fff8ffd0fff0,unpack 2 0x5645⟩
def n13 : Node := ⟨5,0xedcba0875943210,0x8201,0xfe02ff30fe60fe20,unpack 2 0x5695⟩
def n14 : Node := ⟨5,0xbedc0a9807543210,0x881,0xf880fc00f8007800,unpack 2 0x76bf⟩
def n15 : Node := ⟨5,0xedcba9837540210,0x8009,0xffc8ffecffd8ff48,unpack 2 0x7637⟩
def n16 : Node := ⟨5,0xe0dcba9807543210,0x4081,0xcc00e0004000c000,unpack 2 0x76ef⟩
def n17 : Node := ⟨5,0xedc0a98b7543210,0x8801,0xf808fcc0f980f880,unpack 2 0x76b7⟩
def n18 : Node := ⟨5,0xbedc0a9870543201,0x842,0xf880fc00f8007800,unpack 2 0x10bf⟩
def n19 : Node := ⟨5,0xedcba9872543001,0x8006,0xfffcfffefffcffbc,unpack 2 0x1026⟩
def n20 : Node := ⟨5,0xe0dcba9870543201,0x4042,0xcc00e0004000c000,unpack 2 0x10ef⟩
def n21 : Node := ⟨5,0xedcba9875043201,0x8022,0xffe6fff0ffa0ffe0,unpack 2 0x1056⟩
def n22 : Node := ⟨5,0xedcba9807543201,0x8082,0xffccffa0ffc0ffc0,unpack 2 0x1076⟩
def n23 : Node := ⟨5,0xedcba9870543021,0x8044,0xfffefffdfffefffe,unpack 2 0x1021⟩
def n24 : Node := ⟨5,0xedcb0987a543201,0x8402,0xfc04fe60fcc0fc40,unpack 2 0x10a6⟩
def n25 : Node := ⟨5,0xedcba9870043251,0x8060,0xffe0fff3ffe6ffe2,unpack 2 0x1051⟩
def n26 : Node := ⟨5,0xbedc00987a543210,0xc01,0xf880fc00f8007800,unpack 2 0xa6bf⟩
def n27 : Node := ⟨5,0xe0dcb0987a543210,0x4401,0xcc00e0004000c000,unpack 2 0xa6ef⟩
def n28 : Node := ⟨5,0xedcb9087a543210,0x8201,0xfe60ff00fa00fe00,unpack 2 0xa69a⟩
def n29 : Node := ⟨5,0xedc0b987a543210,0x8801,0xfcc0fa00fc00fc00,unpack 2 0xa6ba⟩
def n30 : Node := ⟨5,0xdcbe987a543210,0xc001,0xc040e600cc00c400,unpack 2 0xa6ea⟩
def n31 : Node := ⟨5,0xbedc0a9870503214,0x850,0xf880fc00f8007800,unpack 2 0x40bf⟩
def n32 : Node := ⟨5,0xe0dcba9870503214,0x4050,0xcc00e0004000c000,unpack 2 0x40ef⟩
def n33 : Node := ⟨5,0xedcba9875003214,0x8030,0xffe6fff0ffa0ffe0,unpack 2 0x4056⟩
def n34 : Node := ⟨5,0xedcba9807503214,0x8090,0xffccffa0ffc0ffc0,unpack 2 0x4076⟩
def n35 : Node := ⟨5,0xedcba9870053214,0x8060,0xfff3ffe8fff0fff0,unpack 2 0x4054⟩
def n36 : Node := ⟨5,0xedcb0987a503214,0x8410,0xfc04fe60fcc0fc40,unpack 2 0x40a6⟩
def n37 : Node := ⟨5,0xedcba9070583214,0x8140,0xff01ff98ff30ff10,unpack 2 0x4084⟩

theorem parts : openNodes depth 2 beginNode=[n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,n31,n32,n33,n34,n35,n36,n37] := by decide +kernel

theorem portion0 : passes depth pages n0=true := by decide +kernel
theorem portion1 : passes depth pages n1=true := by decide +kernel
theorem portion2 : passes depth pages n2=true := by decide +kernel
theorem portion3 : passes depth pages n3=true := by decide +kernel
theorem portion4 : passes depth pages n4=true := by decide +kernel
theorem portion5 : passes depth pages n5=true := by decide +kernel
theorem portion6 : passes depth pages n6=true := by decide +kernel
theorem portion7 : passes depth pages n7=true := by decide +kernel
theorem portion8 : passes depth pages n8=true := by decide +kernel
theorem portion9 : passes depth pages n9=true := by decide +kernel
theorem portion10 : passes depth pages n10=true := by decide +kernel
theorem portion11 : passes depth pages n11=true := by decide +kernel
theorem portion12 : passes depth pages n12=true := by decide +kernel
theorem portion13 : passes depth pages n13=true := by decide +kernel
theorem portion14 : passes depth pages n14=true := by decide +kernel
theorem portion15 : passes depth pages n15=true := by decide +kernel
theorem portion16 : passes depth pages n16=true := by decide +kernel
theorem portion17 : passes depth pages n17=true := by decide +kernel
theorem portion18 : passes depth pages n18=true := by decide +kernel
theorem portion19 : passes depth pages n19=true := by decide +kernel
theorem portion20 : passes depth pages n20=true := by decide +kernel
theorem portion21 : passes depth pages n21=true := by decide +kernel
theorem portion22 : passes depth pages n22=true := by decide +kernel
theorem portion23 : passes depth pages n23=true := by decide +kernel
theorem portion24 : passes depth pages n24=true := by decide +kernel
theorem portion25 : passes depth pages n25=true := by decide +kernel
theorem portion26 : passes depth pages n26=true := by decide +kernel
theorem portion27 : passes depth pages n27=true := by decide +kernel
theorem portion28 : passes depth pages n28=true := by decide +kernel
theorem portion29 : passes depth pages n29=true := by decide +kernel
theorem portion30 : passes depth pages n30=true := by decide +kernel
theorem portion31 : passes depth pages n31=true := by decide +kernel
theorem portion32 : passes depth pages n32=true := by decide +kernel
theorem portion33 : passes depth pages n33=true := by decide +kernel
theorem portion34 : passes depth pages n34=true := by decide +kernel
theorem portion35 : passes depth pages n35=true := by decide +kernel
theorem portion36 : passes depth pages n36=true := by decide +kernel
theorem portion37 : passes depth pages n37=true := by decide +kernel

theorem stops : search (gate depth pages) depth seed holes allMask []=true := by
  change passes depth pages beginNode=true
  apply join_front (k:=2)
  rw [parts]
  simp only [List.all_cons,List.all_nil,Bool.and_self,
    portion0,portion1,portion2,portion3,portion4,portion5,portion6,portion7,
    portion8,portion9,portion10,portion11,portion12,portion13,portion14,portion15,
    portion16,portion17,portion18,portion19,portion20,portion21,portion22,portion23,
    portion24,portion25,portion26,portion27,portion28,portion29,portion30,portion31,
    portion32,portion33,portion34,portion35,portion36,portion37]

#print axioms buckets
#print axioms stops
end FourByFour.Fence.R8
end FileSummit8
