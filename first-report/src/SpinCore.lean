/- An explicit Clifford representation over the field with three elements.
Only addition, negation, and signed coordinate permutations are needed. -/
import Witness
namespace FourByFour.Spin

inductive Tri where
  | z | p | n
  deriving Repr, DecidableEq
open Tri

def add3 : Tri → Tri → Tri
  | z, b => b
  | a, z => a
  | p, p => n
  | n, n => p
  | _, _ => z

def neg3 : Tri → Tri
  | p => n
  | n => p
  | z => z

instance : Add Tri := ⟨add3⟩
instance : Neg Tri := ⟨neg3⟩
instance : Zero Tri := ⟨z⟩

def pick {α : Type} [Neg α] (b : Bool) (x : α) : α := if b then -x else x
abbrev V := Nat → Tri
instance : Add V := ⟨fun x y m => x m + y m⟩
instance : Neg V := ⟨fun x m => -x m⟩
instance : Zero V := ⟨fun _ => 0⟩

theorem tnn (x : Tri) : - - x = x := by cases x <;> rfl
theorem tflip (a b : Bool) (x : Tri) :
    pick a (pick b x) = pick (a ^^ b) x := by cases a <;> cases b <;> cases x <;> rfl
theorem tadd (a : Bool) (x y : Tri) : pick a (x+y) = pick a x + pick a y := by
  cases a <;> cases x <;> cases y <;> rfl

@[simp] theorem tneg (a : Bool) (x : Tri) : pick a (-x) = -pick a x := by
  cases a <;> rfl
@[simp] theorem vnn (x : V) : - - x = x := funext fun _ => tnn _
@[simp] theorem vnadd (x y : V) : -(x+y) = -x + -y := funext fun _ => tadd true _ _
theorem vcomm (x y : V) : x+y = y+x := by
  funext m
  change x m + y m = y m + x m
  cases x m <;> cases y m <;> rfl
theorem vassoc (x y z : V) : (x+y)+z = x+(y+z) := by
  funext m
  change (x m + y m)+z m = x m+(y m + z m)
  cases x m <;> cases y m <;> cases z m <;> rfl
@[simp] theorem double (x : V) : x+x = -x := by
  funext m
  change x m + x m = -x m
  cases x m <;> rfl
@[simp] theorem vzero (x : V) : x + 0 = x := by
  funext m
  change x m + z = x m
  cases x m <;> rfl
@[simp] theorem vcan (x : V) : x + -x = 0 := by
  funext m
  change x m + -x m = z
  cases x m <;> rfl
theorem vflip (a b : Bool) (x : V) : pick a (pick b x) = pick (a ^^ b) x := by
  cases a <;> cases b <;> first | rfl | exact vnn x
theorem vpass (a : Bool) (x y : V) : pick a (x+y) = pick a x + pick a y := by
  cases a
  · rfl
  · exact vnadd x y
@[simp] theorem vtoggle (a : Bool) (x : V) : pick (!a) x = -pick a x := by
  cases a <;> first | rfl | exact (vnn x).symm
@[simp] theorem vneg (a : Bool) (x : V) : pick a (-x) = -pick a x := by
  cases a <;> rfl

def low : Nat → Nat → Bool
  | 0, _ => false
  | i+1, m => low i m ^^ m.testBit i

def swapBit (m i : Nat) : Nat := m ^^^ 2^i

theorem low_swap (i j m : Nat) :
    low i (swapBit m j) = (low i m ^^ decide (j < i)) := by
  induction i with
  | zero => simp [low]
  | succ i ih =>
    rw [low, ih, low, swapBit, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : j < i
    · have hne : j ≠ i := by omega
      simp [hi, hne, Nat.lt_succ_of_lt hi]
    by_cases he : j = i
    · simp [he]
    · have hg : ¬ j < i+1 := by omega
      simp [hi, he, hg]

theorem swap_twice (m i : Nat) : swapBit (swapBit m i) i = m := by
  simp [swapBit, Nat.xor_assoc]

theorem swap_comm (m i j : Nat) : swapBit (swapBit m i) j = swapBit (swapBit m j) i := by
  simp only [swapBit, Nat.xor_assoc]
  rw [Nat.xor_comm (2^i)]

/-- Left action of the Clifford generator of the ith site. -/
def e (i : Nat) (v : V) : V := fun m => pick (low i m) (v (swapBit m i))

@[simp] theorem e_add (i : Nat) (x y : V) : e i (x+y) = e i x + e i y :=
  funext fun _ => tadd _ _ _
@[simp] theorem e_neg (i : Nat) (x : V) : e i (-x) = -e i x := funext fun _ => tneg _ _
theorem e_pick (i : Nat) (a : Bool) (x : V) : e i (pick a x) = pick a (e i x) := by
  cases a
  · rfl
  · exact e_neg i x
@[simp] theorem ee (i : Nat) (v : V) : e i (e i v) = v := by
  funext m
  simp only [e, low_swap, swap_twice, tflip]
  simp [pick]
theorem anti {i j : Nat} (h : i ≠ j) (v : V) : e i (e j v) = -e j (e i v) := by
  funext m
  change e i (e j v) m = -(e j (e i v) m)
  simp only [e, low_swap, tflip, swap_comm m j i]
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have hn : ¬j<i := by omega
    cases low i m <;> cases low j m <;> simp [hlt,hn,pick,tnn]
  · have hn : ¬i<j := by omega
    cases low i m <;> cases low j m <;> simp [hgt,hn,pick,tnn]

abbrev Op := V → V

def Linear (f : Op) : Prop := (∀ x y, f (x+y) = f x + f y) ∧ (∀ x, f (-x) = -f x)
theorem Linear.pick {f : Op} (h : Linear f) (s : Bool) (x : V) :
    f (Spin.pick s x) = Spin.pick s (f x) := by cases s; rfl; exact h.2 _
theorem Linear.compose {f g : Op} (hf : Linear f) (hg : Linear g) : Linear (f ∘ g) := by
  constructor <;> intros <;> simp only [Function.comp_apply,hg.1,hf.1,hg.2,hf.2]

end FourByFour.Spin
