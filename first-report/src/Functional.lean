/- Exact evaluation by pulling a single coordinate back across the 48 slides.
   A signed list represents a linear functional. Matching terms cancel, or
   are replaced by their negative when their signs agree (2 = -1). -/
import AbelianPath
namespace FourByFour.Spin
open Tri

abbrev Term := Nat × Bool
abbrev Form := List Term
def atTerm (a : Term) (x : V) : Tri := pick a.2 (x a.1)
def dot : Form → V → Tri
  | [], _ => z
  | a::l, x => atTerm a x + dot l x

def put (u : Term) : Form → Form
  | [] => [u]
  | a::l =>
    if u.1 = a.1 then
      if u.2 = a.2 then (u.1,!u.2)::l else l
    else a::put u l

theorem both_term (s t : Bool) (x y : Tri) :
    (if s = t then pick (!s) x + y else y) = pick s x + (pick t x + y) := by
  cases s <;> cases t <;> cases x <;> cases y <;> rfl

theorem tcomm (a b c : Tri) : a + (b + c) = b + (a + c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem tassoc (a b c : Tri) : a + (b + c) = (a + b) + c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem dot_put (u : Term) (l : Form) (x : V) :
    dot (put u l) x = atTerm u x + dot l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [put]
    split
    · rename_i he
      by_cases hs : u.2 = a.2
      · rw [ite_eq_left hs,dot,dot]
        simpa only [atTerm,he,hs,ite_true] using both_term u.2 a.2 (x u.1) (dot l x)
      · rw [ite_eq_right hs,dot]
        simpa only [atTerm,he,hs,ite_false] using both_term u.2 a.2 (x u.1) (dot l x)
    · rw [dot,ih,dot,tcomm]

def turnTerm (a b : Nat) (u : Term) : Term :=
  (u.1,u.2 ^^ sgn a b)
def pairTerm (a b : Nat) (u : Term) : Term :=
  let j := swapBit u.1 b
  (swapBit j a, (u.2 ^^ sgn a b) ^^ (low b u.1 ^^ low a j))
def pullOne (a b : Nat) : Form → Form
  | [] => []
  | u::l => put (turnTerm a b u) (put (pairTerm a b u) (pullOne a b l))

theorem pick_at (s : Bool) (x : V) (i : Nat) : pick s x i = pick s (x i) := by
  cases s <;> rfl
theorem at_split (a b : Nat) (u : Term) (x : V) :
    atTerm u (slide a b x) = atTerm (turnTerm a b u) x + atTerm (pairTerm a b u) x := by
  unfold atTerm slide r
  rw [pick_at,tflip]
  change pick _ (x u.1 + e b (e a x) u.1) = _
  rw [tadd]
  simp only [e,turnTerm,pairTerm,tflip,Bool.xor_assoc]

theorem dot_pull_one (a b : Nat) (l : Form) (x : V) :
    dot (pullOne a b l) x = dot l (slide a b x) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [pullOne,dot_put,dot_put,ih,dot,at_split,tassoc]

def pull : List Move → Form → Form
  | [], l => l
  | m::w, l => pullOne m.1 m.2 (pull w l)

theorem dot_pull (w : List Move) (l : Form) (x : V) :
    dot (pull w l) x = dot l (spin w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih => rw [pull, dot_pull_one,ih]; rfl

theorem pull_app (u v : List Move) (l : Form) : pull (u++v) l = pull u (pull v l) := by
  induction u with
  | nil => rfl
  | cons m u ih => rw [List.cons_append,pull,ih]; rfl

end FourByFour.Spin
