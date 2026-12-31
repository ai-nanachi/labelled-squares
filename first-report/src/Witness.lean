/- The finite witness for thirteen labelled tiles.
   Site numbers run across rows from the top left. A label is its initial site.
   A board lists current positions in label order. No native evaluation. -/
import Init

namespace FourByFour

abbrev Move := Nat × Nat
abbrev Board := List Nat
def start : Board := [0,1,2,3,7,8,9,10,11,12,13,14,15]
def holeStart : Board := [4,5,6]
def first : List Move := [(1,5),(0,1),(5,4),(4,0)]
def second : List Move := [(10,6),(9,10),(6,5),(5,9)]
def undo (w : List Move) := w.reverse.map Prod.swap
def path : List Move := first ++ second ++ undo first ++ undo second

def adjacent (a b : Nat) : Bool :=
  (a < 16 && b < 16) &&
    ((a / 4 == b / 4 && (a+1 == b || b+1 == a)) || a+4 == b || b+4 == a)

def jump (m : Move) (x : Nat) : Nat := if x == m.1 then m.2 else x

def play (s : Board) : List Move → Option Board
  | [] => some s
  | m :: rest =>
    if adjacent m.1 m.2 && s.contains m.1 && !(s.contains m.2)
    then play (s.map (jump m)) rest
    else none

def trace (i : Nat) (w : List Move) := w.foldl (fun x m => jump m x) i

/-- Count crossings of the positive horizontal ray by the vector from y to x.
At a crossing the moving step is vertical and its horizontal component is fixed.
An endpoint on the ray belongs to the non-positive half. -/
def cross (x y u v : Nat) : Int :=
  if (x % 4 > y % 4) then
    if x/4 ≤ y/4 ∧ u/4 > v/4 then 1
    else if x/4 > y/4 ∧ u/4 ≤ v/4 then -1 else 0
  else 0

def turns (x y : Nat) : List Move → Int
  | [] => 0
  | m :: t =>
    let u := jump m x
    let v := jump m y
    cross x y u v + turns u v t

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: t => t.map (fun y => (x,y)) ++ pairs t

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem size_witness : start.length = 13 ∧ path.length = 16 ∧
    (pairs start).length = 78 := by decide +kernel

theorem legal_closed : play start path = some start := by decide +kernel
theorem exchange_a : play start first = some [1,0,2,3,7,8,9,10,11,12,13,14,15] := by decide +kernel
theorem exchange_b : play start second = some [0,1,2,3,7,8,10,9,11,12,13,14,15] := by decide +kernel

theorem lifted_holes : play holeStart (path.map Prod.swap) = some [5,6,4] := by decide +kernel

theorem all_pairs_zero :
    (pairs start).all (fun p => turns p.1 p.2 path == 0) = true := by decide +kernel

theorem separate_pair (p : Nat × Nat) (h : p ∈ pairs start) :
    turns p.1 p.2 path = 0 :=
  eq_of_beq (List.all_eq_true.mp all_pairs_zero p h)

theorem includesPair {s : List Nat} (sorted : s.Pairwise (· < ·))
    {i j : Nat} (hi : i ∈ s) (hj : j ∈ s) (hlt : i < j) :
    (i,j) ∈ pairs s := by
  induction s with
  | nil => simp at hi
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp sorted
    simp only [List.mem_cons] at hi hj
    rw [pairs, List.mem_append]
    rcases hi with rfl | hi
    · rcases hj with rfl | hj
      · exact False.elim ((Nat.lt_irrefl _) hlt)
      · exact .inl (List.mem_map.mpr ⟨j,hj,rfl⟩)
    · rcases hj with rfl | hj
      · exact False.elim ((Nat.lt_asymm (ha i hi)) hlt)
      · exact .inr (ih hs hi hj)

theorem winding_zero {i j : Nat} (hi : i ∈ start) (hj : j ∈ start) (h : i < j) :
    turns i j path = 0 :=
  separate_pair (i,j) (includesPair (by decide +kernel : start.Pairwise (· < ·)) hi hj h)

theorem calibrate :
    turns 0 1 (first ++ first) = 1 ∧ turns 9 10 (second ++ second) = -1 := by decide +kernel

#print axioms legal_closed
#print axioms all_pairs_zero
#print axioms winding_zero
#print axioms calibrate
end FourByFour
