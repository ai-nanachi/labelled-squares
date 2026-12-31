/- Token schedules for a labelled puzzle. Even names mark tiles, odd
   names mark vacancies. Each name is assigned when first used.
   An event swaps two tokens, whereas a Move lists the two sites. -/
import Witness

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
