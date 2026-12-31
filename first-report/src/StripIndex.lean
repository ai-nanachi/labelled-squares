import StripConsequences
noncomputable section

/- Original file NineGrid.lean -/
section FileNineGrid
/- Geometry of the three-hole strip. Symbols use one-based ranks. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Words FourByFour.Strip.Grp
variable {G : Type} [Grp G]

def order := [0,1,2,3,7,6,5,4,8,9,10,11]
def triples : List (Nat × Nat × Nat) := [
  (0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(1,3,9),(1,4,8),(1,4,9),(1,5,7),(1,5,8),(1,5,9),(1,6,7),(1,6,8),(1,6,9),(1,7,8),(1,7,9)]
def after (m i : Nat) := m ^^^ (17 * 2^i)
def position (m i : Nat) := 1 + (order.takeWhile (· != i)).countP m.testBit
def code (m i : Nat) : Int :=
  let p := position m i
  let q := position (after m i) (i+4)
  if p=q then 0 else Int.ofNat (1+triples.idxOf (i/4,p,q))
def onBoard (m : Nat) := m < 4096 && order.countP m.testBit == 9
def desc (m i : Nat) :=
  i<8 && m.testBit i && !m.testBit (i+4) && code m i ≤ 22

def legal (s i j : Nat) :=
  onBoard s && i<j && i+4 != j && desc s i && desc s j &&
  desc (after s i) j && desc (after s j) i

def square (s i j : Nat) : W :=
  [code s i, code (after s i) j, -code (after s j) i, -code s j].filter (· != 0)

def tests : List (Nat × Nat × Nat) := [
  (511,5,6),
  (511,5,7),
  (511,6,7),
  (959,2,7),
  (991,1,6),
  (991,1,7),
  (1007,0,6),
  (1007,0,7),
  (1015,6,7),
  (1279,5,7),
  (1471,2,5),
  (1471,5,7),
  (1519,0,5),
  (1527,5,7),
  (1951,1,2),
  (1951,1,7),
  (1967,0,2),
  (1967,0,7),
  (1975,2,7),
  (1981,2,7),
  (1999,0,1),
  (2007,1,7),
  (2014,1,7),
  (2023,0,7),
  (2303,5,6),
  (2431,5,6),
  (2527,1,6),
  (2543,0,6),
  (2911,1,6),
  (2927,0,6),
  (3023,0,6),
  (3038,1,6),
  (3263,2,5),
  (3311,0,5),
  (3391,2,5),
  (3439,0,5),
  (3517,2,5),
  (3871,1,2),
  (3887,0,2),
  (3919,0,1),
  (3983,0,2),
  (3998,1,2),
  (4013,0,2)]

def cells : List W := [
  [22,20,-19,-20],
  [22,17,-19,-17],
  [20,17,-16,-17],
  [11,14,-10,-17],
  [9,17,-8,-20],
  [9,14,-8,-17],
  [5,17,-4,-20],
  [5,14,-4,-17],
  [17,14,-13,-14],
  [21,17,-18,-17],
  [11,19,-11,-19],
  [19,17,-15,-17],
  [5,19,-4,-21],
  [19,14,-15,-14],
  [8,7,-8,-11],
  [8,14,-7,-17],
  [4,7,-4,-11],
  [4,14,-3,-17],
  [10,12,-14],
  [7,12,-6,-14],
  [4,3,-4,-9],
  [8,12,-7,-14],
  [3,12,-2,-14],
  [4,12,-3,-14],
  [21,19,-18,-19],
  [19,16,-15,-16],
  [9,16,-8,-19],
  [5,16,-4,-19],
  [8,13,-7,-16],
  [4,13,-3,-16],
  [4,16,-3,-19],
  [3,13,-2,-16],
  [11,18,-11,-18],
  [5,18,-4],
  [10,15,-10,-15],
  [4,15,-3,-18],
  [7,15,-7,-15],
  [7,6,-7,-10],
  [3,6,-3,-10],
  [3,2,-3,-8],
  [3,7,-3,-11],
  [2,1,-2,-7],
  [3,1,-3,-7]]

def gridLaw (f : Nat → G) :=
  ∀ m i j, (m,i,j) ∈ tests → legal m i j=true → known f (square m i j)

private theorem allTests {f : Nat → G} (hf : gridLaw f) (u : List (Nat × Nat × Nat)) (c : List W)
    (sub : u ⊆ tests) (ok : u.all (fun (m,i,j) => legal m i j) = true)
    (hw : u.map (fun (m,i,j) => square m i j) = c) : ∀ w ∈ c, known f w := by
  intro w h
  rw [← hw] at h
  obtain ⟨⟨m,i,j⟩,ht,rfl⟩ := List.mem_map.mp h
  exact hf m i j (sub ht) (List.all_eq_true.mp ok (m,i,j) ht)

theorem laws {f : Nat → G} (hf : gridLaw f) : ∀ w ∈ cells, known f w :=
  allTests hf tests cells (fun x h => h) (by decide +kernel) (by decide +kernel)

def T : W := [8,-3]
def X : W := T++T

def ex (s : Nat) :=
  let m := s ^^^ 34 ^^^ 3 ^^^ 48
  [code s 1,-code (m ^^^ 17) 0]

theorem exchange :
    onBoard 3983=true ∧ 3983 % 16 = 15 ∧ 3983/16%16=8 ∧ ex 3983=T := by decide +kernel

def transport (j : Int) (i : Nat) :=
  let (_,p,q) := triples[j.natAbs-1]?.getD (0,0,0)
  if j=0 then i
  else if 0<j then (if i=p then q else if p<i ∧ i≤q then i-1 else i)
  else (if i=q then p else if p≤i ∧ i<q then i+1 else i)

def perm (w : W) (i : Nat) := w.foldl (fun k j => transport j k) i

end FourByFour.Nine
end FileNineGrid

/- Original file NineClasp.lean -/
section FileNineClasp
/- Two special factors and 84 geometric relations. No corner square is
   set to one in this part. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Words FourByFour.Strip.Grp
variable {G : Type} [Grp G]

abbrev Block := Int × W
def source (i : Int) : W :=
  if i.natAbs=45 then X else cells[i.natAbs-1]?.getD []
def form (b : Block) := bar b.2 ++ polar (source b.1) (decide (b.1 < 0)) ++ b.2
def expand (l : List Block) : W := l.flatMap form
def exceptional (b : Block) : Bool := b.1.natAbs==45

theorem trivial {f : Nat → G} (h : gridLaw f) {b : Block} (hb : exceptional b = false) :
    known f (form b) := by
  have he : b.1.natAbs ≠ 45 := fun e => by simp [exceptional,e] at hb
  have hs : known f (source b.1) := by
    rw [source,ite_eq_right he]
    cases ht : cells[b.1.natAbs-1]? with
    | none => rfl
    | some r => exact laws h r (List.mem_of_getElem? ht)
  exact (hs.polar _).conj _

theorem thin {f : Nat → G} (h : gridLaw f) (l : List Block) :
    read f (expand l) = read f (expand (l.filter exceptional)) := by
  unfold expand
  induction l with
  | nil => rfl
  | cons u l ih =>
    cases h' : exceptional u with
    | false =>
      simp only [List.flatMap_cons,read_app,List.filter_cons,h',Bool.false_eq_true,
        ite_false]
      rw [show read f (form u)=1 from trivial h h',left,ih]
    | true =>
      simp only [List.filter_cons,h',ite_true,List.flatMap_cons,read_app]
      rw [ih]

theorem typed {f : Nat → G} {p q : W} :
    read f (expand [(45,p),(-45,q)]) =
    conjug (read f p) (read f X) * (conjug (read f q) (read f X))⁻¹ := by
  change read f ((bar p ++ X ++ p) ++ ((bar q ++ bar X ++ q) ++ [])) = _
  simp only [List.append_nil,read_app,read_bar,conjug,rev,dual]
  simp only [assoc]

theorem turns_equal {f : Nat → G} (h : gridLaw f) (l : List Block) (p q : W)
    (ht : l.filter exceptional = [(45,p),(-45,q)])
    (he : reduce (expand l) = []) :
    Comm (read f X) (read f (p++bar q)) := by
  have hk : read f (expand l)=1 := (read_reduce f _).symm.trans (by rw [he];rfl)
  rw [thin h,ht,typed] at hk
  have equal : conjug (read f p) (read f X) = conjug (read f q) (read f X) := by
    apply rc (a:=(conjug (read f q) (read f X))⁻¹)
    rw [hk,rinv]
  have g := congrArg (conjug ((read f q)⁻¹)) equal
  rw [conjug_conjug,conjug_conjug,rinv,show conjug (1:G) (read f X) = 1⁻¹ * read f X * 1 from rfl,inv_unique (left 1),left,right] at g
  unfold Comm
  rw [read_app,read_bar]
  apply lc (a:=(read f p * (read f q)⁻¹)⁻¹)
  rw [← assoc _ _ (read f X),linv,left,← assoc]
  exact g

end FourByFour.Nine
end FileNineClasp

/- Original file Orbit.lean -/
section FileOrbit
/- Raw free identity for changing the parity of the spectator ordering. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Words FourByFour.Strip.Grp

def blocks : List Block := [
  (-41,[3,7,-3,-11,3,-4,11,4,-3,-11,3,-4,11]),
  (17,[4,7,-3,-11,3,-4,11]),
  (-43,[3,2,-3,-11,3,6,-2,1,-4]),
  (40,[3,2,-3,-8,7,3,-1,2,-3,-11,3,6,-2,1,-4]),
  (45,[3,12,-7,-14,3,-8,3,12,2,-3,-11,3,6,-2,1,-4]),
  (-22,[8,12,-7,-14,3,-8,3,12,2,-3,-11,3,6,-2,1,-4]),
  (23,[3,12,-2,-14,3,12,1,-3,-11,3,6,-2,1,-4]),
  (42,[2,1,-2,-7,-14,3,12,1,-3,-11,3,6,-2,1,-4]),
  (42,[2,1,-2,1,-3,-11,3,6,-2,1,-4]),
  (-22,[3,12,1,-2,1,-3,-11,3,6,-2,1,-4]),
  (23,[3,12,-2,7,-12,-8,3,12,1,-2,1,-3,-11,3,6,-2,1,-4]),
  (-4,[11,14,-10,-17,11,14,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (39,[3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-31,[4,16,-3,11,-19,-11,4,8,-4,16,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (11,[19,11,-19,-11,4,8,-4,16,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-41,[3,7,-3,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-29,[8,13,-3,-16,4,-8,16,-3,11,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (30,[4,13,-3,-16,4,-8,16,7,-3,-16,4,-8,16,-3,11,-19,-11,17,11,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-24,[4,12,-3,-14,4,-8,14,7,-3,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (22,[8,12,-3,-14,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (18,[4,14,-3,-17,4,8,-4,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (41,[3,7,-3,-11,-17,4,8,-4,16,-19,-11,17,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (12,[17,15,-17,-19,9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-6,[9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (27,[9,14,-8,15,-17,8,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-37,[15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-14,[14,15,-14,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (16,[8,14,-7,-17,8,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,3,6,-3,-7,8,-11,3,6,-2,1,-3,-11,3,6,-2,1,-4]),
  (-41,[3,7,-3,-11,-19,4,16,7,-16,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-31,[4,16,-3,-19,4,16,7,-16,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (11,[11,4,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (31,[4,16,-3,-11,-19,11,4,-8,-11,8,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-15,[8,7,-4,-11,4,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (17,[4,7,-4,-11,4,-8,11,8,-4,-11,4,16,7,-16,-8,-11,8,4,1,-4,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-21,[4,3,-4,-9,-11,9,4,1,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-17,[4,7,-4,-11,9,4,1,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-43,[3,1,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (21,[4,3,-4,-9,4,7,3,-4,-9,-11,9,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-27,[9,16,-8,-19,9,16,-7,-8,11,-19,9,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (15,[8,7,-8,-19,9,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-11,[19,11,-19,-11,9,16,7,-16,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (27,[9,16,-8,11,-19,-11,9,16,7,-16,4,-1,-4,16,7,-16,-8,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-40,[3,2,-3,7,-8,3,-7,2,-3,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-15,[8,7,-8,3,-7,2,-3,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (41,[3,2,-3,7,-8,4,1,-4,-11,4,6,-2,1,-4]),
  (-40,[3,7,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (41,[3,7,-3,-11,8,3,-2,7,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-23,[3,12,-2,7,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (22,[8,12,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-23,[3,12,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (22,[8,12,-7,2,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-45,[3,12,-7,2,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]),
  (-16,[8,14,-7,-17,8,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (14,[14,15,-14,-19,14,-7,15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (37,[15,-17,8,-19,14,-7,8,-14,16,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (-27,[9,14,-8,15,-17,8,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (6,[9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (-12,[17,15,-17,-19,9,14,-8,15,-17,8,-16,14,-8,15,-17,8,-19,14,-7,8,-11,4,6,-2,1,-4]),
  (4,[11,14,-10,-17,19,11,-19,14,-10,4,6,-2,1,-4]),
  (-11,[19,11,-19,14,-10,-17,19,11,-19,14,-10,4,6,-2,1,-4]),
  (-41,[3,7,-3,-11,-17,4,8,-4,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-18,[4,14,-3,-17,4,8,-4,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-22,[8,12,-3,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (24,[4,12,-3,-14,4,-8,14,7,-3,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-30,[4,13,-3,-16,4,-8,16,7,-3,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (29,[8,13,-3,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (31,[4,16,-3,-19,4,8,-4,16,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (41,[3,7,-3,-11,-19,4,8,-4,16,-11,-19,17,11,-14,16,-11,-19,17,11,-14,16,-19,14,-10,4,6,-2,1,-4]),
  (-24,[4,12,-3,-7,-17,8,4,12,-1,-14,-4,8,4,6,-2,1,-4]),
  (-16,[8,14,-7,-17,8,4,12,-1,-14,-4,8,4,6,-2,1,-4]),
  (18,[4,14,-3,-17,8,4,6,-2,1,-4]),
  (43,[3,1,-3,-7,-17,8,4,6,-2,1,-4]),
  (19,[10,12,-14,10,1,-4]),
  (-39,[3,12,-1,-14,10,1,-4]),
  (-19,[10,3,-6,12,-1,-14,10,1,-4]),
  (23,[3,12,-2,-12,3,-6,12,-1,-14,10,1,-4]),
  (-23,[3,12,-2,-14,8,3,-2,12,-2,-14,8,3,-6,12,-1,-14,10,1,-4]),
  (40,[3,12,-2,-14,8,3,-6,12,-1,-14,10,1,-4]),
  (-42,[-14,8,12,2,-1,-12,2,-6,12,-1,-14,10,1,-4]),
  (22,[8,12,-7,-14,8,12,2,-1,-2,-14,8,12,2,-1,-12,2,-6,12,-1,-14,10,1,-4]),
  (-19,[10,12,-3,-17,4,10,-4,14,-17,4,10,1,-4]),
  (-18,[4,14,-3,-17,4,10,-4,14,-17,4,10,1,-4]),
  (24,[4,12,-3,-17,4,10,1,-4]),
  (-22,[8,12,-7,-17,8,10,-8,4,1,-4]),
  (16,[8,14,-7,-17,8,10,-8,14,-17,8,10,-8,4,1,-4]),
  (19,[10,12,-7,-17,8,10,-8,14,-17,8,10,-8,4,1,-4])]

def startP : W := [3,12,-7,-14,3,-8,3,12,2,-3,-11,3,6,-2,1,-4]
def endQ : W := [3,12,-7,2,-3,-11,8,4,1,-4,-11,4,6,-2,1,-4]
def carry : W := startP ++ bar endQ

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

theorem cancels : reduce (expand blocks) = [] := by decide +kernel

theorem centralizer {G : Type} [Grp G] {f : Nat → G} (h : gridLaw f) :
    Comm (read f X) (read f carry) :=
  turns_equal h blocks startP endQ (by decide +kernel) cancels

theorem odd_spectator :
    [1,2,3,4,5,6,7,8,9].map (perm (carry ++ T)) = [1,2,3,4,5,7,6,8,9] := by
  decide +kernel

theorem transported {G : Type} [Grp G] {f : Nat → G} (h : gridLaw f) :
    Comm (read f X) (read f (carry ++ T)) := by
  rw [read_app]
  apply (centralizer h).pair
  rw [X,read_app]
  exact assoc _ _ _

#print axioms transported
#print axioms odd_spectator
end FourByFour.Nine
end FileOrbit

/- Original file NineBound.lean -/
section FileNineBound
/- The upper bound for the nine-tile quotient, obtained from geometric
   square laws and a single corner-square identity. -/
namespace FourByFour.Nine
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G : Type} [Grp G] {f : Nat → G}

def Y : W := [9,-4,9,-4]
def origin := cells ++ [Y, X]


theorem square_diff {a b c d : G}
    (p : a*b*c⁻¹*d⁻¹=1) : a*b=d*c := by
  apply rc (a:=c⁻¹)
  apply rc (a:=d⁻¹)
  rw [p, assoc d c,rinv,right,rinv]

theorem conjugate_relation {a b c d e k : G} (g : a*b=d*c) (h : e*b=d*k)
    (t : Invol (c*k⁻¹)) : Invol (a*e⁻¹) := by
  have he : (a*e⁻¹)*d=d*(c*k⁻¹) := by
    apply rc (a:=k)
    rw [assoc _ d k,← h,assoc a e⁻¹,← assoc e⁻¹,linv,left,g,assoc,assoc c k⁻¹,linv,right]
  exact same_square he.symm t

theorem second_corner (g : gridLaw f) (x : known f X) : known f Y := by
  have m := laws g [9,14,-8,-17] (by decide +kernel)
  have n := laws g [4,14,-3,-17] (by decide +kernel)
  change f 9 * (f 14 * ((f 8)⁻¹ * ((f 17)⁻¹ * 1))) = 1 at m
  change f 4 * (f 14 * ((f 3)⁻¹ * ((f 17)⁻¹ * 1))) = 1 at n
  change f 8 * ((f 3)⁻¹ * (f 8 * ((f 3)⁻¹ * 1))) = 1 at x
  change f 9 * ((f 4)⁻¹ * (f 9 * ((f 4)⁻¹ * 1))) = 1
  simp only [right,← assoc] at m n
  rw [right,← assoc (f 8)]
    at x
  rw [right,← assoc (f 9)]
  exact conjugate_relation (square_diff m) (square_diff n) x

theorem nine_bound (h : gridLaw f) (x : known f X) : Bound f (alphabet 22) 725760 := by
  have homes : ∀ w ∈ origin, known f w := by
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact laws h w hw
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact second_corner h x
      · exact x
  have ini : Facts f Signed.Data.db 0 := fun i h₁ h₂ => by omega
  have chk : seedCheck origin Signed.Data.db 0 Signed.Data.turns = true := by decide +kernel
  exact Signed.Data.bound (seed homes ini chk)

#print axioms nine_bound
end FourByFour.Nine
end FileNineBound
