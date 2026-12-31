import SquareMoves

/- Schedules.lean -/
section FileSchedules
/- Token schedules for a labelled puzzle. Even names mark tiles, odd
   names mark vacancies. Each name is assigned when first used.
   An event swaps two tokens, whereas a Move lists the two sites. -/

namespace FourByFour.Schedule
abbrev Script := List Move
def opposite (m : Move) : Move := (m.2,m.1)
def remap (f : Nat → Nat) (m : Move) : Move := (f m.1,f m.2)
def switch (m : Move) (i : Nat) :=
  if i=m.1 then m.2 else if i=m.2 then m.1 else i

def locate : Script → Nat → Nat
  | [],i => i
  | m::q,i => switch m (locate q i)

def sites : Script → Script
  | [] => []
  | m::q => m :: (sites q).map (remap (switch m))

def apart (m t : Move) : Bool :=
  m.1 != t.1 && m.1 != t.2 && m.2 != t.1 && m.2 != t.2

/-- Test for a reverse ahead, up to intervening independent slides. -/
def back (m : Move) : Script → Bool
  | [] => false
  | t::q => (t==opposite m) || (apart m t && back m q)

def cut : Script → Bool
  | [] => false
  | m::w => back m w

def loopCut (w : Script) :=
  (List.range w.length).any fun i => cut (w.drop i ++ w.take i)

def distinct : List Nat → List Nat
  | [] => []
  | x::v => let t := distinct v; if t.contains x then t else x::t

theorem distinct_mem (v : List Nat) (i : Nat) : i∈distinct v ↔ i∈v := by
  induction v generalizing i with
  | nil => simp [distinct]
  | cons x v ih =>
    simp only [distinct,List.mem_cons]
    split
    · rename_i h
      rw [ih i]
      exact ⟨.inr,fun e => e.elim (fun k => k.symm ▸
        (ih x).mp (List.contains_iff_mem.mp h)) id⟩
    · rw [List.mem_cons,ih]

theorem distinct_nodup (v : List Nat) : (distinct v).Nodup := by
  induction v with
  | nil => exact .nil
  | cons a v ih =>
    simp only [distinct]
    split
    · exact ih
    · rename_i n
      exact List.nodup_cons.mpr ⟨fun k => n (List.contains_iff_mem.mpr k),ih⟩

def tiles (p : Script) := distinct (p.map Prod.fst)
def blanks (p : Script) := distinct (p.map Prod.snd)

def offers (p : Script) :=
  let left := (2*p.length)::tiles p
  let right := if (blanks p).length<3 then (2*p.length+1)::blanks p else blanks p
  left.flatMap fun a => right.map fun b => (a,b)

def need (p : Script) (i : Nat) :=
  if (p.map Prod.fst).count i % 2 = 1 then 1
  else if locate p i = i then 0 else 2

def debt (p : Script) := ((tiles p).map (need p)).sum

def neighbours (w : Script) (i : Nat) :=
  distinct (w.filterMap fun e => if e.1==i then some e.2 else
    if e.2==i then some e.1 else none)

def clashes (w : Script) (i j : Nat) : Bool :=
  if i=j then false else
  let l := neighbours w i
  let t := l.filter (fun k => (neighbours w j).contains k)
  (l.contains j && !t.isEmpty) || 2 < t.length

def inadmissible (w : Script) :=
  let s := distinct (w.map Prod.fst)
  s.any fun i => s.any fun j => clashes w i j

/-- All names are local. The integers below do not yet specify
    physical sites of the board. -/
def patterns : List Script := [
  [(0,1),(1,3),(3,5),(5,0),(0,1),(1,3),(3,5),(5,0)],
  [(0,1),(1,3),(4,0),(3,4),(0,1),(4,0),(1,3),(3,4)],
  [(0,1),(1,3),(4,0),(3,4),(0,1),(1,3),(4,0),(3,4)],
  [(0,1),(1,3),(4,0),(0,1),(3,4),(4,0),(1,3),(3,4)],
  [(0,1),(1,3),(4,0),(0,1),(3,4),(1,3),(4,0),(3,4)],
  [(0,1),(1,3),(4,1),(1,7),(3,1),(1,0),(7,1),(1,4)],
  [(0,1),(2,0),(1,5),(5,2),(0,1),(2,0),(1,5),(5,2)],
  [(0,1),(2,0),(1,5),(5,2),(0,1),(1,5),(2,0),(5,2)],
  [(0,1),(2,0),(1,5),(0,1),(5,2),(2,0),(1,5),(5,2)],
  [(0,1),(2,0),(1,5),(0,1),(5,2),(1,5),(2,0),(5,2)],
  [(0,1),(2,0),(0,5),(1,0),(0,9),(5,0),(0,2),(9,0)],
  [(0,1),(2,3),(1,2),(3,0),(2,3),(0,1),(3,0),(1,2)],
  [(0,1),(2,3),(1,2),(3,0),(2,3),(0,1),(1,2),(3,0)],
  [(0,1),(2,3),(1,2),(3,0),(0,1),(2,3),(3,0),(1,2)],
  [(0,1),(2,3),(1,2),(3,0),(0,1),(2,3),(1,2),(3,0)],
  [(0,1),(2,3),(3,0),(1,2),(2,3),(0,1),(3,0),(1,2)],
  [(0,1),(2,3),(3,0),(1,2),(2,3),(0,1),(1,2),(3,0)],
  [(0,1),(2,3),(3,0),(1,2),(0,1),(2,3),(3,0),(1,2)],
  [(0,1),(2,3),(3,0),(1,2),(0,1),(2,3),(1,2),(3,0)]]

def endCheck (w : Script) : Bool :=
  loopCut w || inadmissible w || patterns.contains w

/-- With a tight budget, an event must use one of the steps
    charged to its tile. If just one was charged, it must go home. -/
def pay (p : Script) (m : Move) : Bool :=
  let n := need p m.1
  n != 0 && (n != 1 || locate p m.2 == m.1)

def tree : Script → Nat → Bool
  | p,0 => if debt p=0 then endCheck (sites p) else true
  | p,k+1 =>
    let d := debt p
    if k+1 < d then true else
    (offers p).all fun m =>
      (k < d && !pay p m) || back (remap (locate p) m) (sites p).reverse ||
        tree (p++[m]) k

end FourByFour.Schedule
end FileSchedules

/- Bends.lean -/
section FileBends
/- The words here are chronological sequences of site pairs, independent
   of a choice of names for tiles. The eight representatives are supplied
   with access paths. Membership in the family does not use these paths. -/
namespace FourByFour.Schedule

def records : List (Script × Script) := [
  ([(1,5),(5,4),(9,5),(5,6),(4,5),(5,1),(6,5),(5,9)],[]),
  ([(1,5),(5,6),(9,5),(5,4),(6,5),(5,1),(4,5),(5,9)],[]),
  ([(9,8),(13,9),(9,10),(8,9),(9,5),(10,9),(9,13),(5,9)],[(8,4),(10,6)]),
  ([(9,10),(13,9),(9,8),(10,9),(9,5),(8,9),(9,13),(5,9)],[(8,4),(10,6)]),
  ([(2,6),(6,5),(7,6),(6,10),(5,6),(6,2),(10,6),(6,7)],[(8,4),(9,8),(10,9)]),
  ([(2,6),(6,7),(10,6),(6,5),(7,6),(6,2),(5,6),(6,10)],[(7,6),(6,5),(5,4)]),
  ([(11,10),(10,6),(14,10),(10,9),(6,10),(10,11),(9,10),(10,14)],[(8,4),(9,5),(10,9),(9,8)]),
  ([(10,9),(11,10),(10,14),(9,10),(10,6),(14,10),(10,11),(6,10)],[(8,4),(9,5),(12,8),(13,12),(14,13)])]

def times (w : Script) : List Script :=
  (List.range 8).flatMap fun i =>
    let u := w.drop i ++ w.take i
    [u,undo u]

def family := records.flatMap fun e => times e.1

theorem number : family.length=128 := by decide +kernel

def fork (a b c d e : Nat) : Script :=
  [(a,b),(b,c),(d,b),(b,e),(c,b),(b,a),(e,b),(b,d)]
def startMid : Script → Script
  | [] => []
  | m::q => q++[m]
def bent (a c : Nat) := a%4 != c%4 && a/4 != c/4

def atStart (i : Nat) : Script → Bool
  | [] => false
  | m::p => m.1==i || (m.2 != i && atStart i p)

def isTurn (w : Script) : Bool :=
  match w with
  | (a,b)::(u,_)::(v,_)::_ =>
    let j := if u=b then v else u
    (a != j) && atStart a w && atStart j w && (turns a j w  !=  0)
  | _ => false

def near (i : Nat) := (List.range 16).filter (adjacent i)
def around (a b c d : Nat) : List Script := [
  [(a,b),(b,c),(d,a),(c,d),(a,b),(d,a),(b,c),(c,d)],
  [(a,b),(b,c),(d,a),(c,d),(a,b),(b,c),(d,a),(c,d)],
  [(a,b),(b,c),(d,a),(a,b),(c,d),(d,a),(b,c),(c,d)],
  [(a,b),(b,c),(d,a),(a,b),(c,d),(b,c),(d,a),(c,d)],
  [(a,b),(d,a),(b,c),(c,d),(a,b),(d,a),(b,c),(c,d)],
  [(a,b),(d,a),(b,c),(c,d),(a,b),(b,c),(d,a),(c,d)],
  [(a,b),(d,a),(b,c),(a,b),(c,d),(d,a),(b,c),(c,d)],
  [(a,b),(d,a),(b,c),(a,b),(c,d),(b,c),(d,a),(c,d)],
  [(a,b),(c,d),(b,c),(d,a),(c,d),(a,b),(d,a),(b,c)],
  [(a,b),(c,d),(b,c),(d,a),(c,d),(a,b),(b,c),(d,a)],
  [(a,b),(c,d),(b,c),(d,a),(a,b),(c,d),(d,a),(b,c)],
  [(a,b),(c,d),(b,c),(d,a),(a,b),(c,d),(b,c),(d,a)],
  [(a,b),(c,d),(d,a),(b,c),(c,d),(a,b),(d,a),(b,c)],
  [(a,b),(c,d),(d,a),(b,c),(c,d),(a,b),(b,c),(d,a)],
  [(a,b),(c,d),(d,a),(b,c),(a,b),(c,d),(d,a),(b,c)],
  [(a,b),(c,d),(d,a),(b,c),(a,b),(c,d),(b,c),(d,a)]]

def quadOK (a b c d : Nat) : Bool :=
  if adjacent d a && a != c && b != d then (around a b c d).all isTurn else true

def testFaces (a : Nat) : Bool :=
  (near a).all fun b => (near b).all fun c => (near c).all (quadOK a b c)

def accepted (w : Script) : Bool := isTurn w || family.contains w

def crossOK (a b c d e : Nat) : Bool :=
  if a != c && a != d && a != e && c != d && c != e && d != e then
    accepted (fork a b c d e) && accepted (startMid (fork a b c d e))
  else true

def testArms (b : Nat) : Bool :=
  let n := near b
  n.all fun a => n.all fun c => n.all fun d => n.all fun e => crossOK a b c d e

end FourByFour.Schedule
end FileBends

/- TestOrbit.lean -/
section FileTestOrbit
namespace FourByFour.Schedule
open Spin

def silent (s : Board) (w : Script) :=
  s.all fun i => s.all fun j => i==j || turns i j w == 0

def audit (u : Script × Script) : Bool :=
  let w := u.1
  match play start u.2 with
  | none => false
  | some s => w.length==8 && play s w==some s &&
    silent s w && pull (w++w++w) [(0,false)] == [(0,true)]

end FourByFour.Schedule
end FileTestOrbit

/- Availability.lean -/
section FileAvailability
/- A move records the source and target sites. A site first seen
   as a target has to start empty. We scan before choosing any labels. -/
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
end FileAvailability

/- TreeCert.lean -/
section FileTreeCert
namespace FourByFour.Schedule
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

-- Exposing the first levels bounds kernel memory at checking time.
def layer (p : Script) :=
  ((offers p).filter fun m => !(back (remap (locate p) m) (sites p).reverse)).map
    (fun m => p++[m])

theorem step_up (p : Script) (k : Nat)
    (ok : ∀ q∈layer p, tree q k=true) : tree p (k+1)=true := by
  rw [tree]; dsimp only
  split
  · rfl
  apply List.all_eq_true.mpr
  intro m u
  cases z : back (remap (locate p) m) (sites p).reverse with
  | true => simp
  | false =>
    have h : p++[m]∈layer p :=
      List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨u,by simp [z]⟩,rfl⟩
    simp [ok _ h]

-- Independent pieces of the complete, non-random search.
theorem node012345 : tree [(0,1),(2,3),(4,5)] 5=true := by decide +kernel
theorem node012341 : tree [(0,1),(2,3),(4,1)] 5=true := by decide +kernel
theorem node012343 : tree [(0,1),(2,3),(4,3)] 5=true := by decide +kernel
theorem node012305 : tree [(0,1),(2,3),(0,5)] 5=true := by decide +kernel
theorem node012303 : tree [(0,1),(2,3),(0,3)] 5=true := by decide +kernel
theorem node012325 : tree [(0,1),(2,3),(2,5)] 5=true := by decide +kernel
theorem node012321 : tree [(0,1),(2,3),(2,1)] 5=true := by decide +kernel
theorem node012145 : tree [(0,1),(2,1),(4,5)] 5=true := by decide +kernel
theorem node012141 : tree [(0,1),(2,1),(4,1)] 5=true := by decide +kernel
theorem node012105 : tree [(0,1),(2,1),(0,5)] 5=true := by decide +kernel
theorem node012101 : tree [(0,1),(2,1),(0,1)] 5=true := by decide +kernel
theorem node012125 : tree [(0,1),(2,1),(2,5)] 5=true := by decide +kernel
theorem node010345 : tree [(0,1),(0,3),(4,5)] 5=true := by decide +kernel
theorem node010341 : tree [(0,1),(0,3),(4,1)] 5=true := by decide +kernel
theorem node010343 : tree [(0,1),(0,3),(4,3)] 5=true := by decide +kernel
theorem node010305 : tree [(0,1),(0,3),(0,5)] 5=true := by decide +kernel
theorem node010301 : tree [(0,1),(0,3),(0,1)] 5=true := by decide +kernel

theorem node0123 : tree [(0,1),(2,3)] 6=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(2,3),(4,5)],
    [(0,1),(2,3),(4,1)],
    [(0,1),(2,3),(4,3)],
    [(0,1),(2,3),(0,5)],
    [(0,1),(2,3),(0,3)],
    [(0,1),(2,3),(2,5)],
    [(0,1),(2,3),(2,1)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node012345
  · exact node012341
  · exact node012343
  · exact node012305
  · exact node012303
  · exact node012325
  · exact node012321

theorem node0121 : tree [(0,1),(2,1)] 6=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(2,1),(4,5)],
    [(0,1),(2,1),(4,1)],
    [(0,1),(2,1),(0,5)],
    [(0,1),(2,1),(0,1)],
    [(0,1),(2,1),(2,5)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact node012145
  · exact node012141
  · exact node012105
  · exact node012101
  · exact node012125

theorem node0103 : tree [(0,1),(0,3)] 6=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(0,3),(4,5)],
    [(0,1),(0,3),(4,1)],
    [(0,1),(0,3),(4,3)],
    [(0,1),(0,3),(0,5)],
    [(0,1),(0,3),(0,1)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact node010345
  · exact node010341
  · exact node010343
  · exact node010305
  · exact node010301

theorem node01 : tree [(0,1)] 7=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(2,3)],
    [(0,1),(2,1)],
    [(0,1),(0,3)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact node0123
  · exact node0121
  · exact node0103

theorem tree_all : tree [] 8=true := by
  apply step_up
  intro q h
  change q∈[[(0,1)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact node01

#print axioms tree_all
end FourByFour.Schedule
end FileTreeCert

/- FaceCert.lean -/
section FileFaceCert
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
end FileFaceCert

/- OrbitCert.lean -/
section FileOrbitCert
namespace FourByFour.Schedule
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Only one loop for each centred bent pairing requires evaluation. -/
theorem audit_all : records.all audit=true := by decide +kernel

#print axioms audit_all
end FourByFour.Schedule
end FileOrbitCert

/- Atlas.lean -/
section FileAtlas
/- A table by occupancy, with sites numbered 0 to 15 in row order.
   Write n,w,b,e,s for north, west, centre, east and south.
   All vacancy triples are in strictly increasing order. -/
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
end FileAtlas

/- DoubleFork.lean -/
section FileDoubleFork
/- Two adjacent trivalent vertices give a length-twelve passage.
   Each row supplies the sorted vacancies, an access path and the loop.
   The length and the sign are checked separately from the access cost. -/
namespace FourByFour.Schedule

abbrev Entry := Board × Script × Script
def routes12 : List Entry := [
  ([0,1,3],[(0,4),(1,5),(2,6),(3,2)],
    [(2,1),(6,2),(2,3),(1,2),(5,1),(1,0),(2,1),(3,2),(2,6),(1,2),(0,1),(1,5)]),
  ([0,2,3],[(0,4),(1,5),(2,1),(3,2),(2,6)],
    [(6,2),(2,3),(1,2),(5,1),(1,0),(2,1),(3,2),(2,6),(1,2),(0,1),(1,5),(2,1)]),
  ([0,3,5],[(0,4),(2,6),(3,2)],
    [(1,5),(2,1),(6,2),(2,3),(1,2),(5,1),(1,0),(2,1),(3,2),(2,6),(1,2),(0,1)]),
  ([0,3,6],[(0,4),(1,5),(2,1),(3,2)],
    [(2,3),(1,2),(5,1),(1,0),(2,1),(3,2),(2,6),(1,2),(0,1),(1,5),(2,1),(6,2)]),
  ([0,4,12],[(0,4),(4,5),(8,4),(5,6),(4,5),(12,8)],
    [(5,4),(4,0),(8,4),(9,8),(8,12),(4,8),(0,4),(4,5),(8,4),(12,8),(8,9),(4,8)]),
  ([0,5,12],[(0,4),(4,5),(8,4),(5,6),(12,8)],
    [(4,0),(8,4),(9,8),(8,12),(4,8),(0,4),(4,5),(8,4),(12,8),(8,9),(4,8),(5,4)]),
  ([0,8,12],[(0,4),(4,5),(8,4),(5,6),(4,5),(12,8),(8,4)],
    [(4,8),(5,4),(4,0),(8,4),(9,8),(8,12),(4,8),(0,4),(4,5),(8,4),(12,8),(8,9)]),
  ([0,9,12],[(0,4),(4,5),(8,4),(5,6),(9,5),(12,8)],
    [(8,9),(4,8),(5,4),(4,0),(8,4),(9,8),(8,12),(4,8),(0,4),(4,5),(8,4),(12,8)]),
  ([3,6,15],[(0,4),(1,0),(2,1),(3,2),(9,5),(10,9),(11,10),(15,11)],
    [(7,6),(11,7),(10,11),(11,15),(7,11),(6,7),(7,3),(11,7),(15,11),(11,10),(7,11),(3,7)]),
  ([3,7,15],[(0,4),(1,0),(2,1),(3,2),(9,5),(7,6),(10,9),(11,10),(15,11)],
    [(11,7),(10,11),(11,15),(7,11),(6,7),(7,3),(11,7),(15,11),(11,10),(7,11),(3,7),(7,6)]),
  ([3,10,15],[(0,4),(1,0),(2,1),(3,2),(9,5),(7,6),(11,7),(10,9),(15,11)],
    [(11,15),(7,11),(6,7),(7,3),(11,7),(15,11),(11,10),(7,11),(3,7),(7,6),(11,7),(10,11)]),
  ([3,11,15],[(0,4),(1,0),(2,1),(3,2),(9,5),(7,6),(11,7),(10,9),(14,10),(15,14)],
    [(10,11),(11,15),(7,11),(6,7),(7,3),(11,7),(15,11),(11,10),(7,11),(3,7),(7,6),(11,7)]),
  ([9,12,15],[(8,4),(9,5),(7,6),(11,7),(12,8),(15,11)],
    [(13,12),(14,13),(10,14),(14,15),(13,14),(12,13),(13,9),(14,13),(15,14),(14,10),(13,14),(9,13)]),
  ([10,12,15],[(8,4),(9,5),(7,6),(11,7),(12,8),(10,9),(15,11)],
    [(14,10),(13,14),(9,13),(13,12),(14,13),(10,14),(14,15),(13,14),(12,13),(13,9),(14,13),(15,14)]),
  ([12,13,15],[(8,4),(9,5),(7,6),(11,7),(12,8),(13,9),(15,11)],
    [(9,13),(13,12),(14,13),(10,14),(14,15),(13,14),(12,13),(13,9),(14,13),(15,14),(14,10),(13,14)]),
  ([12,14,15],[(8,4),(9,5),(7,6),(11,7),(12,8),(10,9),(14,10),(15,11)],
    [(13,14),(9,13),(13,12),(14,13),(10,14),(14,15),(13,14),(12,13),(13,9),(14,13),(15,14),(14,10)])]

def exceptional := routes12.map Prod.fst

def verify12 (t : Entry) : Bool :=
  let w := t.2.2
  match play start t.2.1 with
  | none => false
  | some s => gaps s==t.1 && w.length==12 && play s w==some s &&
      silent s w && Spin.pull (w++w++w) [(0,false)] == [(0,true)]

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

theorem four0 : ((routes12.drop 0).take 4).all verify12=true := by decide +kernel
theorem four4 : ((routes12.drop 4).take 4).all verify12=true := by decide +kernel
theorem four8 : ((routes12.drop 8).take 4).all verify12=true := by decide +kernel
theorem four12 : ((routes12.drop 12).take 4).all verify12=true := by decide +kernel

theorem merge12 {l : List Entry}
    (a : (l.take 4).all verify12=true) (b : (l.drop 4).all verify12=true) :
    l.all verify12=true := by
  rw [← List.take_append_drop 4 l,List.all_append,a,b]
  rfl

theorem check12 : routes12.all verify12=true := by
  apply merge12 (l:=routes12) four0
  apply merge12 four4
  rw [List.drop_drop]
  apply merge12 four8
  rw [List.drop_drop]
  apply merge12 four12
  rfl

theorem sixteen : exceptional.Nodup ∧ exceptional.length=16 ∧
    exceptional.all (fun v => !(keys.contains v))=true := by decide +kernel

#print axioms check12
end FourByFour.Schedule
end FileDoubleFork

/- Plans.lean -/
section FilePlans
/- Short access paths for every initial vacancy set.
   Each record contains an increasing triple and single-tile slides.
   Neither the endpoints nor the costs are assumed correct. -/

namespace FourByFour.Schedule
abbrev Plan := Board × Script

def tips : List Board := [[0,1,4],[2,3,7],[8,12,13],[11,14,15]]

def street (a b : Nat) :=
  a%4-b%4+(b%4-a%4)+(a/4-b/4)+(b/4-a/4)

def toStar (v : Board) (b : Nat) :=
  (v.map (fun x => street x b - 1)).sum

/-- Manhattan cost with one correction for a corner blockage. -/
def cost (v : Board) : Nat :=
  if tips.contains v then 2 else
    min (min (toStar v 5) (toStar v 6)) (min (toStar v 9) (toStar v 10))

def proposal (v : Board) : Nat := if exceptional.contains v then 12 else 8+2*cost v

def fits (t : Plan) : Bool :=
  match play t.1 (t.2.map Prod.swap) with
  | none => false
  | some u =>
    let a := (List.range 16).filter u.contains
    let k := proposal t.1
    (keys.contains a && k==8+2*t.2.length ||
     exceptional.contains a && k==12+2*t.2.length) && k≤18

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def menu0 : List Plan := [
  ([13,14,15],[(11,15),(9,13)]),
  ([12,14,15],[]),
  ([12,13,15],[]),
  ([12,13,14],[(10,14),(8,12)]),
  ([11,14,15],[(10,11),(11,15)]),
  ([11,13,15],[(14,15),(9,13)]),
  ([11,13,14],[(9,13)]),
  ([11,12,15],[(14,15),(8,12),(9,8)]),
  ([11,12,14],[(8,12),(9,8)]),
  ([11,12,13],[(10,11),(8,12)]),
  ([10,14,15],[(11,15)]),
  ([10,13,15],[(11,15),(9,13)]),
  ([10,13,14],[(9,13)]),
  ([10,12,15],[]),
  ([10,12,14],[(13,14),(8,12)]),
  ([10,12,13],[(8,12)]),
  ([10,11,15],[(14,15)]),
  ([10,11,14],[]),
  ([10,11,13],[(9,13)]),
  ([10,11,12],[(8,12),(9,8)]),
  ([9,14,15],[(11,15)]),
  ([9,13,15],[(11,15),(10,11)]),
  ([9,13,14],[(10,14)]),
  ([9,12,15],[]),
  ([9,12,14],[(10,14),(8,12)]),
  ([9,12,13],[(8,12)]),
  ([9,11,15],[(14,15)]),
  ([9,11,14],[]),
  ([9,11,13],[(10,11)]),
  ([9,11,12],[(10,11),(8,12)]),
  ([9,10,15],[(11,15)]),
  ([9,10,14],[]),
  ([9,10,13],[]),
  ([9,10,12],[(8,12)]),
  ([9,10,11],[]),
  ([8,14,15],[(11,15),(9,8)]),
  ([8,13,15],[(11,15),(10,11)]),
  ([8,13,14],[(10,14)]),
  ([8,12,15],[(13,12),(11,15),(10,11)]),
  ([8,12,14],[(13,12),(10,14)]),
  ([8,12,13],[(9,8),(8,12)]),
  ([8,11,15],[(14,15),(9,8)]),
  ([8,11,14],[(9,8)]),
  ([8,11,13],[(10,11)]),
  ([8,11,12],[(13,12),(10,11)]),
  ([8,10,15],[(14,15),(13,14)]),
  ([8,10,14],[(13,14)]),
  ([8,10,13],[]),
  ([8,10,12],[(13,12)]),
  ([8,10,11],[(9,8)]),
  ([8,9,15],[(11,15),(10,11)]),
  ([8,9,14],[(10,14)]),
  ([8,9,13],[]),
  ([8,9,12],[(13,12)]),
  ([8,9,11],[(10,11)]),
  ([8,9,10],[])]

def menu1 : List Plan := [
  ([7,14,15],[(11,15),(6,7)]),
  ([7,13,15],[(11,15),(9,13),(6,7)]),
  ([7,13,14],[(9,13),(6,7)]),
  ([7,12,15],[(11,15),(8,12),(9,8),(6,7)]),
  ([7,12,14],[(8,12),(9,8),(6,7)]),
  ([7,12,13],[(8,12),(6,7),(5,6)]),
  ([7,11,15],[(14,15),(6,7)]),
  ([7,11,14],[(6,7)]),
  ([7,11,13],[(9,13),(6,7)]),
  ([7,11,12],[(8,12),(9,8),(6,7)]),
  ([7,10,15],[(11,15),(6,7)]),
  ([7,10,14],[(6,7)]),
  ([7,10,13],[(9,13),(5,9)]),
  ([7,10,12],[(8,12),(4,8),(5,4)]),
  ([7,10,11],[(6,7)]),
  ([7,9,15],[(11,15),(6,7)]),
  ([7,9,14],[(6,7)]),
  ([7,9,13],[(6,7),(5,6)]),
  ([7,9,12],[(8,12),(6,7),(4,8)]),
  ([7,9,11],[(6,7)]),
  ([7,9,10],[(5,9)]),
  ([7,8,15],[(11,15),(9,8),(6,7)]),
  ([7,8,14],[(9,8),(6,7)]),
  ([7,8,13],[(6,7),(5,6)]),
  ([7,8,12],[(13,12),(6,7),(5,6)]),
  ([7,8,11],[(9,8),(6,7)]),
  ([7,8,10],[(4,8),(5,4)]),
  ([7,8,9],[(6,7),(4,8)]),
  ([6,14,15],[(11,15)]),
  ([6,13,15],[(11,15),(9,13)]),
  ([6,13,14],[(9,13)]),
  ([6,12,15],[(11,15),(8,12),(9,8)]),
  ([6,12,14],[(8,12),(9,8)]),
  ([6,12,13],[(8,12),(5,6)]),
  ([6,11,15],[(14,15)]),
  ([6,11,14],[]),
  ([6,11,13],[(9,13)]),
  ([6,11,12],[(8,12),(9,8)]),
  ([6,10,15],[(11,15)]),
  ([6,10,14],[]),
  ([6,10,13],[(5,6)]),
  ([6,10,12],[(8,12),(5,6)]),
  ([6,10,11],[]),
  ([6,9,15],[(11,15)]),
  ([6,9,14],[]),
  ([6,9,13],[(5,6)]),
  ([6,9,12],[(8,12),(4,8)]),
  ([6,9,11],[]),
  ([6,9,10],[]),
  ([6,8,15],[(11,15),(9,8)]),
  ([6,8,14],[(9,8)]),
  ([6,8,13],[(5,6)]),
  ([6,8,12],[(13,12),(5,6)]),
  ([6,8,11],[(9,8)]),
  ([6,8,10],[(5,6)]),
  ([6,8,9],[(4,8)])]

def menu2 : List Plan := [
  ([6,7,15],[(11,15),(10,11)]),
  ([6,7,14],[(10,14)]),
  ([6,7,13],[(9,13),(5,9)]),
  ([6,7,12],[(8,12),(4,8),(5,4)]),
  ([6,7,11],[(10,11)]),
  ([6,7,10],[]),
  ([6,7,9],[(5,9)]),
  ([6,7,8],[(4,8),(5,4)]),
  ([5,14,15],[(11,15),(6,5)]),
  ([5,13,15],[(11,15),(10,11)]),
  ([5,13,14],[(10,14)]),
  ([5,12,15],[(11,15),(10,11),(8,12)]),
  ([5,12,14],[(10,14),(8,12)]),
  ([5,12,13],[(8,12)]),
  ([5,11,15],[(14,15),(6,5)]),
  ([5,11,14],[(6,5)]),
  ([5,11,13],[(10,11)]),
  ([5,11,12],[(10,11),(8,12)]),
  ([5,10,15],[(11,15),(7,11)]),
  ([5,10,14],[(13,14)]),
  ([5,10,13],[]),
  ([5,10,12],[(8,12)]),
  ([5,10,11],[(7,11)]),
  ([5,9,15],[(11,15),(10,11)]),
  ([5,9,14],[(10,14)]),
  ([5,9,13],[]),
  ([5,9,12],[(8,12)]),
  ([5,9,11],[(10,11)]),
  ([5,9,10],[]),
  ([5,8,15],[(11,15),(10,11)]),
  ([5,8,14],[(10,14)]),
  ([5,8,13],[]),
  ([5,8,12],[(13,12)]),
  ([5,8,11],[(10,11)]),
  ([5,8,10],[]),
  ([5,8,9],[]),
  ([5,7,15],[(11,15),(10,11)]),
  ([5,7,14],[(10,14)]),
  ([5,7,13],[(9,13),(6,7)]),
  ([5,7,12],[(8,12),(6,7),(4,8)]),
  ([5,7,11],[(10,11)]),
  ([5,7,10],[]),
  ([5,7,9],[(6,7)]),
  ([5,7,8],[(6,7),(4,8)]),
  ([5,6,15],[(11,15),(7,11)]),
  ([5,6,14],[(10,14)]),
  ([5,6,13],[(9,13)]),
  ([5,6,12],[(8,12),(4,8)]),
  ([5,6,11],[(7,11)]),
  ([5,6,10],[]),
  ([5,6,9],[]),
  ([5,6,8],[(4,8)]),
  ([5,6,7],[]),
  ([4,14,15],[(11,15),(5,4),(6,5)]),
  ([4,13,15],[(11,15),(10,11),(5,4)]),
  ([4,13,14],[(10,14),(5,4)])]

def menu3 : List Plan := [
  ([4,12,15],[(11,15),(10,11),(8,12),(5,4)]),
  ([4,12,14],[(10,14),(8,12),(5,4)]),
  ([4,12,13],[(8,12),(5,4)]),
  ([4,11,15],[(14,15),(5,4),(6,5)]),
  ([4,11,14],[(5,4),(6,5)]),
  ([4,11,13],[(10,11),(5,4)]),
  ([4,11,12],[(10,11),(8,12),(5,4)]),
  ([4,10,15],[(11,15),(7,11),(5,4)]),
  ([4,10,14],[(13,14),(5,4)]),
  ([4,10,13],[(5,4)]),
  ([4,10,12],[(8,12),(5,4)]),
  ([4,10,11],[(7,11),(5,4)]),
  ([4,9,15],[(11,15),(7,11),(6,7)]),
  ([4,9,14],[(10,14),(6,10)]),
  ([4,9,13],[(5,4)]),
  ([4,9,12],[(8,12),(5,4)]),
  ([4,9,11],[(7,11),(6,7)]),
  ([4,9,10],[(6,10)]),
  ([4,8,15],[(11,15),(10,11),(5,4)]),
  ([4,8,14],[(10,14),(5,4)]),
  ([4,8,13],[(5,4)]),
  ([4,8,12],[(13,12),(5,4)]),
  ([4,8,11],[(10,11),(5,4)]),
  ([4,8,10],[(5,4)]),
  ([4,8,9],[(5,4)]),
  ([4,7,15],[(11,15),(10,11),(5,4)]),
  ([4,7,14],[(10,14),(5,4)]),
  ([4,7,13],[(9,13),(6,7)]),
  ([4,7,12],[(8,12),(9,8),(6,7)]),
  ([4,7,11],[(10,11),(5,4)]),
  ([4,7,10],[(5,4)]),
  ([4,7,9],[(6,7)]),
  ([4,7,8],[(9,8),(6,7)]),
  ([4,6,15],[(11,15),(10,11),(9,10)]),
  ([4,6,14],[(10,14),(9,10)]),
  ([4,6,13],[(9,13)]),
  ([4,6,12],[(8,12),(9,8)]),
  ([4,6,11],[(10,11),(9,10)]),
  ([4,6,10],[(9,10)]),
  ([4,6,9],[]),
  ([4,6,8],[(9,8)]),
  ([4,6,7],[(5,4)]),
  ([4,5,15],[(11,15),(7,11),(6,7)]),
  ([4,5,14],[(10,14),(6,10)]),
  ([4,5,13],[(9,13)]),
  ([4,5,12],[(8,12),(9,8)]),
  ([4,5,11],[(7,11),(6,7)]),
  ([4,5,10],[(6,10)]),
  ([4,5,9],[]),
  ([4,5,8],[(9,8)]),
  ([4,5,7],[(6,7)]),
  ([4,5,6],[]),
  ([3,14,15],[(11,15),(2,3),(6,2)]),
  ([3,13,15],[(11,15),(9,13),(2,3),(6,2)]),
  ([3,13,14],[(9,13),(2,3),(6,2)]),
  ([3,12,15],[(11,15),(8,12),(9,8),(2,3),(6,2)])]

def menu4 : List Plan := [
  ([3,12,14],[(8,12),(9,8),(2,3),(6,2)]),
  ([3,12,13],[(8,12),(2,3),(1,2),(5,1)]),
  ([3,11,15],[]),
  ([3,11,14],[(2,3),(6,2)]),
  ([3,11,13],[(9,13),(2,3),(6,2)]),
  ([3,11,12],[(8,12),(9,8),(2,3),(6,2)]),
  ([3,10,15],[]),
  ([3,10,14],[(2,3),(6,2)]),
  ([3,10,13],[(9,13),(5,9),(2,3)]),
  ([3,10,12],[(8,12),(4,8),(5,4),(2,3)]),
  ([3,10,11],[(7,11),(2,3)]),
  ([3,9,15],[(11,15),(2,3),(6,2)]),
  ([3,9,14],[(2,3),(6,2)]),
  ([3,9,13],[(2,3),(1,2),(5,1)]),
  ([3,9,12],[(8,12),(4,8),(2,3),(1,2)]),
  ([3,9,11],[(2,3),(6,2)]),
  ([3,9,10],[(5,9),(2,3)]),
  ([3,8,15],[(11,15),(9,8),(2,3),(6,2)]),
  ([3,8,14],[(9,8),(2,3),(6,2)]),
  ([3,8,13],[(2,3),(1,2),(5,1)]),
  ([3,8,12],[(13,12),(2,3),(1,2),(5,1)]),
  ([3,8,11],[(9,8),(2,3),(6,2)]),
  ([3,8,10],[(4,8),(5,4),(2,3)]),
  ([3,8,9],[(4,8),(2,3),(1,2)]),
  ([3,7,15],[]),
  ([3,7,14],[(10,14),(2,3)]),
  ([3,7,13],[(9,13),(5,9),(2,3)]),
  ([3,7,12],[(8,12),(4,8),(5,4),(2,3)]),
  ([3,7,11],[(10,11),(2,3)]),
  ([3,7,10],[(2,3)]),
  ([3,7,9],[(5,9),(2,3)]),
  ([3,7,8],[(4,8),(5,4),(2,3)]),
  ([3,6,15],[]),
  ([3,6,14],[(10,14),(2,3)]),
  ([3,6,13],[(9,13),(2,3),(1,2)]),
  ([3,6,12],[(8,12),(4,8),(2,3),(1,2)]),
  ([3,6,11],[(7,11),(2,3)]),
  ([3,6,10],[(2,3)]),
  ([3,6,9],[(2,3),(1,2)]),
  ([3,6,8],[(4,8),(2,3),(1,2)]),
  ([3,6,7],[(2,3)]),
  ([3,5,15],[(11,15),(7,11),(2,3)]),
  ([3,5,14],[(10,14),(2,3)]),
  ([3,5,13],[(9,13),(2,3),(1,2)]),
  ([3,5,12],[(8,12),(4,8),(2,3),(1,2)]),
  ([3,5,11],[(7,11),(2,3)]),
  ([3,5,10],[(2,3)]),
  ([3,5,9],[(2,3),(1,2)]),
  ([3,5,8],[(4,8),(2,3),(1,2)]),
  ([3,5,7],[(2,3)]),
  ([3,5,6],[(2,3)]),
  ([3,4,15],[(11,15),(7,11),(5,4),(2,3)]),
  ([3,4,14],[(10,14),(5,4),(2,3)]),
  ([3,4,13],[(9,13),(2,3),(1,2)]),
  ([3,4,12],[(8,12),(9,8),(2,3),(1,2)]),
  ([3,4,11],[(7,11),(5,4),(2,3)])]

def menu5 : List Plan := [
  ([3,4,10],[(5,4),(2,3)]),
  ([3,4,9],[(2,3),(1,2)]),
  ([3,4,8],[(9,8),(2,3),(1,2)]),
  ([3,4,7],[(5,4),(2,3)]),
  ([3,4,6],[(2,3),(1,2)]),
  ([3,4,5],[(2,3),(1,2)]),
  ([2,14,15],[(11,15),(6,2)]),
  ([2,13,15],[(11,15),(9,13),(6,2)]),
  ([2,13,14],[(9,13),(6,2)]),
  ([2,12,15],[(11,15),(8,12),(9,8),(6,2)]),
  ([2,12,14],[(8,12),(9,8),(6,2)]),
  ([2,12,13],[(8,12),(1,2),(5,1)]),
  ([2,11,15],[(14,15),(6,2)]),
  ([2,11,14],[(6,2)]),
  ([2,11,13],[(9,13),(6,2)]),
  ([2,11,12],[(8,12),(9,8),(6,2)]),
  ([2,10,15],[(11,15),(7,11)]),
  ([2,10,14],[(6,2)]),
  ([2,10,13],[(9,13),(5,9)]),
  ([2,10,12],[(8,12),(4,8),(5,4)]),
  ([2,10,11],[(7,11)]),
  ([2,9,15],[(11,15),(6,2)]),
  ([2,9,14],[(6,2)]),
  ([2,9,13],[(1,2),(5,1)]),
  ([2,9,12],[(8,12),(4,8),(1,2)]),
  ([2,9,11],[(6,2)]),
  ([2,9,10],[(5,9)]),
  ([2,8,15],[(11,15),(9,8),(6,2)]),
  ([2,8,14],[(9,8),(6,2)]),
  ([2,8,13],[(1,2),(5,1)]),
  ([2,8,12],[(13,12),(1,2),(5,1)]),
  ([2,8,11],[(9,8),(6,2)]),
  ([2,8,10],[(4,8),(5,4)]),
  ([2,8,9],[(4,8),(1,2)]),
  ([2,7,15],[(11,15),(10,11)]),
  ([2,7,14],[(10,14)]),
  ([2,7,13],[(9,13),(5,9)]),
  ([2,7,12],[(8,12),(4,8),(5,4)]),
  ([2,7,11],[(10,11)]),
  ([2,7,10],[]),
  ([2,7,9],[(5,9)]),
  ([2,7,8],[(4,8),(5,4)]),
  ([2,6,15],[(11,15),(7,11)]),
  ([2,6,14],[(10,14)]),
  ([2,6,13],[(9,13),(1,2)]),
  ([2,6,12],[(8,12),(4,8),(1,2)]),
  ([2,6,11],[(7,11)]),
  ([2,6,10],[]),
  ([2,6,9],[(1,2)]),
  ([2,6,8],[(4,8),(1,2)]),
  ([2,6,7],[]),
  ([2,5,15],[(11,15),(7,11)]),
  ([2,5,14],[(10,14)]),
  ([2,5,13],[(9,13),(1,2)]),
  ([2,5,12],[(8,12),(4,8),(1,2)]),
  ([2,5,11],[(7,11)])]

def menu6 : List Plan := [
  ([2,5,10],[]),
  ([2,5,9],[(1,2)]),
  ([2,5,8],[(4,8),(1,2)]),
  ([2,5,7],[]),
  ([2,5,6],[]),
  ([2,4,15],[(11,15),(7,11),(5,4)]),
  ([2,4,14],[(10,14),(5,4)]),
  ([2,4,13],[(9,13),(1,2)]),
  ([2,4,12],[(8,12),(9,8),(1,2)]),
  ([2,4,11],[(7,11),(5,4)]),
  ([2,4,10],[(5,4)]),
  ([2,4,9],[(1,2)]),
  ([2,4,8],[(9,8),(1,2)]),
  ([2,4,7],[(5,4)]),
  ([2,4,6],[(1,2)]),
  ([2,4,5],[(1,2)]),
  ([2,3,15],[(11,15),(10,11),(7,3)]),
  ([2,3,14],[(10,14),(7,3)]),
  ([2,3,13],[(9,13),(7,3),(5,9)]),
  ([2,3,12],[(8,12),(7,3),(4,8),(5,4)]),
  ([2,3,11],[(10,11),(7,3)]),
  ([2,3,10],[(7,3)]),
  ([2,3,9],[(7,3),(5,9)]),
  ([2,3,8],[(7,3),(4,8),(5,4)]),
  ([2,3,7],[(6,2),(2,3)]),
  ([2,3,6],[(7,3)]),
  ([2,3,5],[(7,3)]),
  ([2,3,4],[(7,3),(5,4)]),
  ([1,14,15],[(11,15),(2,1),(6,2)]),
  ([1,13,15],[(11,15),(10,11),(5,1)]),
  ([1,13,14],[(10,14),(5,1)]),
  ([1,12,15],[(11,15),(10,11),(8,12),(5,1)]),
  ([1,12,14],[(10,14),(8,12),(5,1)]),
  ([1,12,13],[(8,12),(5,1)]),
  ([1,11,15],[(14,15),(2,1),(6,2)]),
  ([1,11,14],[(2,1),(6,2)]),
  ([1,11,13],[(10,11),(5,1)]),
  ([1,11,12],[(10,11),(8,12),(5,1)]),
  ([1,10,15],[(11,15),(7,11),(2,1)]),
  ([1,10,14],[(13,14),(5,1)]),
  ([1,10,13],[(5,1)]),
  ([1,10,12],[(8,12),(5,1)]),
  ([1,10,11],[(7,11),(2,1)]),
  ([1,9,15],[(11,15),(7,11),(6,7)]),
  ([1,9,14],[(10,14),(6,10)]),
  ([1,9,13],[(5,1)]),
  ([1,9,12],[(8,12),(4,8)]),
  ([1,9,11],[(7,11),(6,7)]),
  ([1,9,10],[(6,10)]),
  ([1,8,15],[(11,15),(10,11),(5,1)]),
  ([1,8,14],[(10,14),(5,1)]),
  ([1,8,13],[(5,1)]),
  ([1,8,12],[(13,12),(5,1)]),
  ([1,8,11],[(10,11),(5,1)]),
  ([1,8,10],[(5,1)]),
  ([1,8,9],[(4,8)])]

def menu7 : List Plan := [
  ([1,7,15],[(11,15),(10,11),(2,1)]),
  ([1,7,14],[(10,14),(2,1)]),
  ([1,7,13],[(9,13),(6,7)]),
  ([1,7,12],[(8,12),(6,7),(4,8)]),
  ([1,7,11],[(10,11),(2,1)]),
  ([1,7,10],[(2,1)]),
  ([1,7,9],[(6,7)]),
  ([1,7,8],[(6,7),(4,8)]),
  ([1,6,15],[(11,15),(10,11),(9,10)]),
  ([1,6,14],[(10,14),(9,10)]),
  ([1,6,13],[(9,13)]),
  ([1,6,12],[(8,12),(4,8)]),
  ([1,6,11],[(10,11),(9,10)]),
  ([1,6,10],[(9,10)]),
  ([1,6,9],[]),
  ([1,6,8],[(4,8)]),
  ([1,6,7],[(2,1)]),
  ([1,5,15],[(11,15),(7,11),(6,7)]),
  ([1,5,14],[(10,14),(6,10)]),
  ([1,5,13],[(9,13)]),
  ([1,5,12],[(8,12),(4,8)]),
  ([1,5,11],[(7,11),(6,7)]),
  ([1,5,10],[(6,10)]),
  ([1,5,9],[]),
  ([1,5,8],[(4,8)]),
  ([1,5,7],[(6,7)]),
  ([1,5,6],[]),
  ([1,4,15],[(11,15),(7,11),(6,7)]),
  ([1,4,14],[(10,14),(6,10)]),
  ([1,4,13],[(9,13)]),
  ([1,4,12],[(8,12),(9,8)]),
  ([1,4,11],[(7,11),(6,7)]),
  ([1,4,10],[(6,10)]),
  ([1,4,9],[]),
  ([1,4,8],[(9,8)]),
  ([1,4,7],[(6,7)]),
  ([1,4,6],[]),
  ([1,4,5],[]),
  ([1,3,15],[(11,15),(7,11),(5,1),(2,3)]),
  ([1,3,14],[(10,14),(5,1),(2,3)]),
  ([1,3,13],[(9,13),(2,3),(6,2)]),
  ([1,3,12],[(8,12),(2,3),(6,2),(4,8)]),
  ([1,3,11],[(7,11),(5,1),(2,3)]),
  ([1,3,10],[(5,1),(2,3)]),
  ([1,3,9],[(2,3),(6,2)]),
  ([1,3,8],[(2,3),(6,2),(4,8)]),
  ([1,3,7],[(5,1),(2,3)]),
  ([1,3,6],[(5,1),(2,3)]),
  ([1,3,5],[(2,3),(6,2)]),
  ([1,3,4],[(2,3),(6,2)]),
  ([1,2,15],[(11,15),(7,11),(5,1)]),
  ([1,2,14],[(10,14),(5,1)]),
  ([1,2,13],[(9,13),(6,2)]),
  ([1,2,12],[(8,12),(6,2),(4,8)]),
  ([1,2,11],[(7,11),(5,1)]),
  ([1,2,10],[(5,1)])]

def menu8 : List Plan := [
  ([1,2,9],[(6,2)]),
  ([1,2,8],[(6,2),(4,8)]),
  ([1,2,7],[(5,1)]),
  ([1,2,6],[(5,1)]),
  ([1,2,5],[(6,2)]),
  ([1,2,4],[(6,2)]),
  ([1,2,3],[(7,3),(5,1)]),
  ([0,14,15],[(11,15),(1,0),(2,1),(6,2)]),
  ([0,13,15],[(11,15),(10,11),(1,0),(5,1)]),
  ([0,13,14],[(10,14),(1,0),(5,1)]),
  ([0,12,15],[(11,15),(10,11),(8,12),(1,0),(5,1)]),
  ([0,12,14],[(10,14),(8,12),(1,0),(5,1)]),
  ([0,12,13],[(8,12),(1,0),(5,1)]),
  ([0,11,15],[(14,15),(1,0),(2,1),(6,2)]),
  ([0,11,14],[(1,0),(2,1),(6,2)]),
  ([0,11,13],[(10,11),(1,0),(5,1)]),
  ([0,11,12],[(10,11),(8,12),(1,0),(5,1)]),
  ([0,10,15],[(11,15),(7,11),(1,0),(2,1)]),
  ([0,10,14],[(13,14),(1,0),(5,1)]),
  ([0,10,13],[(1,0),(5,1)]),
  ([0,10,12],[(8,12),(1,0),(5,1)]),
  ([0,10,11],[(7,11),(1,0),(2,1)]),
  ([0,9,15],[(11,15),(7,11),(6,7),(1,0)]),
  ([0,9,14],[(10,14),(6,10),(1,0)]),
  ([0,9,13],[(1,0),(5,1)]),
  ([0,9,12],[]),
  ([0,9,11],[(7,11),(6,7),(1,0)]),
  ([0,9,10],[(6,10),(1,0)]),
  ([0,8,15],[(11,15),(10,11),(1,0),(5,1)]),
  ([0,8,14],[(10,14),(1,0),(5,1)]),
  ([0,8,13],[(1,0),(5,1)]),
  ([0,8,12],[]),
  ([0,8,11],[(10,11),(1,0),(5,1)]),
  ([0,8,10],[(1,0),(5,1)]),
  ([0,8,9],[(4,8),(1,0)]),
  ([0,7,15],[(11,15),(10,11),(1,0),(2,1)]),
  ([0,7,14],[(10,14),(1,0),(2,1)]),
  ([0,7,13],[(9,13),(6,7),(1,0)]),
  ([0,7,12],[(8,12),(6,7),(4,8),(1,0)]),
  ([0,7,11],[(10,11),(1,0),(2,1)]),
  ([0,7,10],[(1,0),(2,1)]),
  ([0,7,9],[(6,7),(1,0)]),
  ([0,7,8],[(6,7),(4,8),(1,0)]),
  ([0,6,15],[(11,15),(10,11),(9,10),(1,0)]),
  ([0,6,14],[(10,14),(9,10),(1,0)]),
  ([0,6,13],[(9,13),(1,0)]),
  ([0,6,12],[(8,12),(4,8),(1,0)]),
  ([0,6,11],[(10,11),(9,10),(1,0)]),
  ([0,6,10],[(9,10),(1,0)]),
  ([0,6,9],[(1,0)]),
  ([0,6,8],[(4,8),(1,0)]),
  ([0,6,7],[(1,0),(2,1)]),
  ([0,5,15],[(11,15),(7,11),(6,7),(1,0)]),
  ([0,5,14],[(10,14),(6,10),(1,0)]),
  ([0,5,13],[(9,13),(1,0)]),
  ([0,5,12],[])]

def menu9 : List Plan := [
  ([0,5,11],[(7,11),(6,7),(1,0)]),
  ([0,5,10],[(6,10),(1,0)]),
  ([0,5,9],[(1,0)]),
  ([0,5,8],[(4,8),(1,0)]),
  ([0,5,7],[(6,7),(1,0)]),
  ([0,5,6],[(1,0)]),
  ([0,4,15],[(11,15),(7,11),(6,7),(1,0)]),
  ([0,4,14],[(10,14),(6,10),(1,0)]),
  ([0,4,13],[(9,13),(1,0)]),
  ([0,4,12],[]),
  ([0,4,11],[(7,11),(6,7),(1,0)]),
  ([0,4,10],[(6,10),(1,0)]),
  ([0,4,9],[(1,0)]),
  ([0,4,8],[(9,8),(1,0)]),
  ([0,4,7],[(6,7),(1,0)]),
  ([0,4,6],[(1,0)]),
  ([0,4,5],[(1,0)]),
  ([0,3,15],[(11,15),(7,11),(1,0),(5,1),(2,3)]),
  ([0,3,14],[(10,14),(1,0),(5,1),(2,3)]),
  ([0,3,13],[(9,13),(4,0),(2,3),(1,2)]),
  ([0,3,12],[(8,12),(2,3),(6,2),(4,8),(1,0)]),
  ([0,3,11],[(7,11),(1,0),(5,1),(2,3)]),
  ([0,3,10],[(1,0),(5,1),(2,3)]),
  ([0,3,9],[(4,0),(2,3),(1,2)]),
  ([0,3,8],[(2,3),(6,2),(4,8),(1,0)]),
  ([0,3,7],[(1,0),(5,1),(2,3)]),
  ([0,3,6],[]),
  ([0,3,5],[]),
  ([0,3,4],[(2,3),(6,2),(1,0)]),
  ([0,2,15],[(11,15),(7,11),(1,0),(5,1)]),
  ([0,2,14],[(10,14),(1,0),(5,1)]),
  ([0,2,13],[(9,13),(4,0),(1,2)]),
  ([0,2,12],[(8,12),(6,2),(4,8),(1,0)]),
  ([0,2,11],[(7,11),(1,0),(5,1)]),
  ([0,2,10],[(1,0),(5,1)]),
  ([0,2,9],[(4,0),(1,2)]),
  ([0,2,8],[(6,2),(4,8),(1,0)]),
  ([0,2,7],[(1,0),(5,1)]),
  ([0,2,6],[(4,0),(1,2)]),
  ([0,2,5],[(4,0),(1,2)]),
  ([0,2,4],[(6,2),(1,0)]),
  ([0,2,3],[]),
  ([0,1,15],[(11,15),(7,11),(6,7),(4,0)]),
  ([0,1,14],[(10,14),(6,10),(4,0)]),
  ([0,1,13],[(9,13),(4,0)]),
  ([0,1,12],[(8,12),(9,8),(4,0)]),
  ([0,1,11],[(7,11),(6,7),(4,0)]),
  ([0,1,10],[(6,10),(4,0)]),
  ([0,1,9],[(4,0)]),
  ([0,1,8],[(9,8),(4,0)]),
  ([0,1,7],[(6,7),(4,0)]),
  ([0,1,6],[(4,0)]),
  ([0,1,5],[(4,0)]),
  ([0,1,4],[(5,1),(1,0)]),
  ([0,1,3],[]),
  ([0,1,2],[(6,2),(4,0)])]

def menus : List Plan := menu0 ++ menu1 ++ menu2 ++ menu3 ++ menu4 ++ menu5 ++ menu6 ++ menu7 ++ menu8 ++ menu9

theorem verifyMenu0 : menu0.all fits=true := by decide +kernel
theorem verifyMenu1 : menu1.all fits=true := by decide +kernel
theorem verifyMenu2 : menu2.all fits=true := by decide +kernel
theorem verifyMenu3 : menu3.all fits=true := by decide +kernel
theorem verifyMenu4 : menu4.all fits=true := by decide +kernel
theorem verifyMenu5 : menu5.all fits=true := by decide +kernel
theorem verifyMenu6 : menu6.all fits=true := by decide +kernel
theorem verifyMenu7 : menu7.all fits=true := by decide +kernel
theorem verifyMenu8 : menu8.all fits=true := by decide +kernel
theorem verifyMenu9 : menu9.all fits=true := by decide +kernel

theorem ready : menus.all fits=true := by
  simp only [menus,List.all_append,
    verifyMenu0,verifyMenu1,verifyMenu2,verifyMenu3,verifyMenu4,
    verifyMenu5,verifyMenu6,verifyMenu7,verifyMenu8,verifyMenu9,Bool.and_self]

#print axioms ready
end FourByFour.Schedule
end FilePlans
