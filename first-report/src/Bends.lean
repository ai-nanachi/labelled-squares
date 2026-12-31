/- The words here are chronological sequences of site pairs, independent
   of a choice of names for tiles. The eight representatives are supplied
   with access paths. Membership in the family does not use these paths. -/
import Schedules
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
