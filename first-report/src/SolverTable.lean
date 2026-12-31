/- A solver that depends only on the three vacancies. Here the
   complementary set is in increasing order. All pairs are tested
   with their actual starting sites as the anchor. -/
import ToCross

namespace FourByFour.Schedule
open LabelledSquare.Motion

def turns8 : List Plan := [
  ([1,4,5],[(6,5),(5,1),(9,5),(5,4),(1,5),(5,6),(4,5),(5,9)]),
  ([1,4,6],[(5,1),(9,5),(5,4),(1,5),(5,6),(4,5),(5,9),(6,5)]),
  ([1,4,9],[(5,1),(6,5),(5,9),(1,5),(5,4),(9,5),(5,6),(4,5)]),
  ([1,5,6],[(4,5),(5,1),(9,5),(5,6),(1,5),(5,4),(6,5),(5,9)]),
  ([1,5,9],[(4,5),(5,1),(6,5),(5,9),(1,5),(5,4),(9,5),(5,6)]),
  ([1,6,9],[(5,1),(4,5),(5,9),(1,5),(5,6),(9,5),(5,4),(6,5)]),
  ([2,5,6],[(7,6),(6,2),(10,6),(6,5),(2,6),(6,7),(5,6),(6,10)]),
  ([2,5,7],[(6,2),(10,6),(6,5),(2,6),(6,7),(5,6),(6,10),(7,6)]),
  ([2,5,10],[(6,2),(7,6),(6,10),(2,6),(6,5),(10,6),(6,7),(5,6)]),
  ([2,6,7],[(5,6),(6,2),(10,6),(6,7),(2,6),(6,5),(7,6),(6,10)]),
  ([2,6,10],[(5,6),(6,2),(7,6),(6,10),(2,6),(6,5),(10,6),(6,7)]),
  ([2,7,10],[(6,2),(5,6),(6,10),(2,6),(6,7),(10,6),(6,5),(7,6)]),
  ([4,5,6],[(1,5),(5,4),(9,5),(5,6),(4,5),(5,1),(6,5),(5,9)]),
  ([4,5,9],[(1,5),(5,4),(6,5),(5,9),(4,5),(5,1),(9,5),(5,6)]),
  ([4,6,9],[(5,4),(1,5),(5,6),(4,5),(5,9),(6,5),(5,1),(9,5)]),
  ([5,6,7],[(2,6),(6,5),(10,6),(6,7),(5,6),(6,2),(7,6),(6,10)]),
  ([5,6,9],[(1,5),(5,6),(4,5),(5,9),(6,5),(5,1),(9,5),(5,4)]),
  ([5,6,10],[(2,6),(6,5),(7,6),(6,10),(5,6),(6,2),(10,6),(6,7)]),
  ([5,7,10],[(6,5),(2,6),(6,7),(5,6),(6,10),(7,6),(6,2),(10,6)]),
  ([5,8,9],[(10,9),(9,5),(13,9),(9,8),(5,9),(9,10),(8,9),(9,13)]),
  ([5,8,10],[(9,5),(13,9),(9,8),(5,9),(9,10),(8,9),(9,13),(10,9)]),
  ([5,8,13],[(9,5),(10,9),(9,13),(5,9),(9,8),(13,9),(9,10),(8,9)]),
  ([5,9,10],[(8,9),(9,5),(13,9),(9,10),(5,9),(9,8),(10,9),(9,13)]),
  ([5,9,13],[(8,9),(9,5),(10,9),(9,13),(5,9),(9,8),(13,9),(9,10)]),
  ([5,10,13],[(9,5),(8,9),(9,13),(5,9),(9,10),(13,9),(9,8),(10,9)]),
  ([6,7,10],[(2,6),(6,7),(5,6),(6,10),(7,6),(6,2),(10,6),(6,5)]),
  ([6,9,10],[(11,10),(10,6),(14,10),(10,9),(6,10),(10,11),(9,10),(10,14)]),
  ([6,9,11],[(10,6),(14,10),(10,9),(6,10),(10,11),(9,10),(10,14),(11,10)]),
  ([6,9,14],[(10,6),(11,10),(10,14),(6,10),(10,9),(14,10),(10,11),(9,10)]),
  ([6,10,11],[(9,10),(10,6),(14,10),(10,11),(6,10),(10,9),(11,10),(10,14)]),
  ([6,10,14],[(9,10),(10,6),(11,10),(10,14),(6,10),(10,9),(14,10),(10,11)]),
  ([6,11,14],[(10,6),(9,10),(10,14),(6,10),(10,11),(14,10),(10,9),(11,10)]),
  ([8,9,10],[(5,9),(9,8),(13,9),(9,10),(8,9),(9,5),(10,9),(9,13)]),
  ([8,9,13],[(5,9),(9,8),(10,9),(9,13),(8,9),(9,5),(13,9),(9,10)]),
  ([8,10,13],[(9,8),(5,9),(9,10),(8,9),(9,13),(10,9),(9,5),(13,9)]),
  ([9,10,11],[(6,10),(10,9),(14,10),(10,11),(9,10),(10,6),(11,10),(10,14)]),
  ([9,10,13],[(5,9),(9,10),(8,9),(9,13),(10,9),(9,5),(13,9),(9,8)]),
  ([9,10,14],[(6,10),(10,9),(11,10),(10,14),(9,10),(10,6),(14,10),(10,11)]),
  ([9,11,14],[(10,9),(6,10),(10,11),(9,10),(10,14),(11,10),(10,6),(14,10)]),
  ([10,11,14],[(6,10),(10,11),(9,10),(10,14),(11,10),(10,6),(14,10),(10,9)])]

def turns12 : List Plan := routes12.map fun t => (t.1,t.2.2)
def endings : List Plan := turns8 ++ turns12

def chosen (v : Board) := endings.find? fun e => e.1==v

def touched (v : Board) (w : Script) := (gaps v).filter (w.map Prod.fst).contains

/-- Against a fixed tile the one-site coordinate bounds suffice.
    Only pairs of moving labels need an explicit choice of axis. -/
def together (v : Board) (w : Script) :=
  let u := touched v w
  u.all (fun i => limited 0 i i w && limited 1 i i w) &&
    (pairs u).all (fun t => pass digit w t.1 t.2)

def through (p : Script) (y : Plan) := p ++ y.2 ++ undo p

def output (x : Plan) : Option Script :=
  (play x.1 (x.2.map Prod.swap)).bind fun u =>
    (chosen (vacancyList u)).map fun y => through x.2 y

/-- The input is the increasing list of vacant sites. A malformed
    input returns none. -/
def solve (v : Board) : Option Script :=
  (menus.find? (fun x => x.1==v)).bind output

def aligned (x : Plan) : Bool :=
  match output x with
  | none => false
  | some w => w.length==slideNumber x.1 && together x.1 w

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
theorem every_turn : turns8.all (fun x => required x.2==x.1 && family.contains x.2)=true :=
  by decide +kernel

theorem aligned0 : menu0.all aligned=true := by decide +kernel
theorem aligned1 : menu1.all aligned=true := by decide +kernel
theorem aligned2 : menu2.all aligned=true := by decide +kernel
theorem aligned3 : menu3.all aligned=true := by decide +kernel
theorem aligned4 : menu4.all aligned=true := by decide +kernel
theorem aligned5 : menu5.all aligned=true := by decide +kernel
theorem aligned6 : menu6.all aligned=true := by decide +kernel
theorem aligned7 : menu7.all aligned=true := by decide +kernel
theorem aligned8 : menu8.all aligned=true := by decide +kernel
theorem aligned9 : menu9.all aligned=true := by decide +kernel

theorem aligned_all : menus.all aligned=true := by
  simp only [menus,List.all_append,
    aligned0,aligned1,aligned2,aligned3,aligned4,
    aligned5,aligned6,aligned7,aligned8,aligned9,Bool.and_self]

#print axioms aligned_all

end FourByFour.Schedule
