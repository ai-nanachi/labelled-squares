/- One-sided checks for a pair of normal paths. All formulas below
   are evaluated by the kernel. The auxiliary directory is only a hint.
   Collisions need no assumption, because both paths see the same
   entry whenever their endpoints agree. -/
import TreeMoves
import Isometry
import Obstruction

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
