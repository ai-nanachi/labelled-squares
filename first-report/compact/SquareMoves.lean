import Init

/- Witness.lean -/
section FileWitness
/- The finite witness for thirteen labelled tiles.
   Site numbers run across rows from the top left. A label is its initial site.
   A board lists current positions in label order. No native evaluation. -/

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
end FileWitness

/- SpinCore.lean -/
section FileSpinCore
/- An explicit Clifford representation over the field with three elements.
Only addition, negation, and signed coordinate permutations are needed. -/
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
end FileSpinCore

/- Slides.lean -/
section FileSlides
/- Elementary transports. In characteristic three, the inverse of 1+e_b e_a
   is -(1+e_a e_b). Reversing an edge therefore flips its prefactor. -/
namespace FourByFour.Spin

theorem shuffle (x y z w : V) : (x+y)+(z+w) = (x+z)+(y+w) := by
  rw [vassoc, ← vassoc y z, vcomm y z, vassoc z y, ← vassoc]

def r (a b : Nat) (x : V) : V := x + e b (e a x)
theorem rlin (a b : Nat) : Linear (r a b) := by
  constructor
  · intro x y
    simp only [r,e_add]
    rw [shuffle]
  · intro x
    simp only [r,e_neg,vnadd]

theorem r_src (a b : Nat) (x : V) : r a b (e a x) = e b (r a b x) := by
  simp only [r,e_add,ee]
  rw [vcomm]

theorem r_dst {a b : Nat} (h : a ≠ b) (x : V) : r a b (e b x) = -e a (r a b x) := by
  simp only [r,e_add]
  rw [anti h x, e_neg, ee, anti h (e a x), ee, vnadd, vnn, vcomm]

theorem r_else {a b i : Nat} (ha : a ≠ i) (hb : b ≠ i) (x : V) :
    r a b (e i x) = e i (r a b x) := by
  simp only [r,e_add]
  rw [anti ha, e_neg, anti hb, vnn]

theorem r_rev {a b : Nat} (h : a ≠ b) (x : V) :
    r b a (r a b x) = -x := by
  unfold r
  rw [e_add,e_add,ee,ee,anti h x, vcomm (-e b (e a x)) x, shuffle, double, vcan, vzero]

def sgn (a b : Nat) : Bool :=
  decide (b<a) ^^ (a%4 == b%4 && a%2 == 1)

theorem sgn_rev {a b : Nat} (h : a ≠ b) : sgn b a = !sgn a b := by
  have hm : (b%4 == a%4 && b%2 == 1) = (a%4 == b%4 && a%2 == 1) := by
    by_cases he : b%4 = a%4
    · have h' : b%2=a%2 := by omega
      simp [he,h']
    · simp [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr (Ne.symm he)]
  unfold sgn
  rw [hm]
  rcases Nat.lt_or_gt_of_ne h with h'|h'
  · have hh : ¬b<a := by omega
    simp [h',hh]
  · have hh : ¬a<b := by omega
    simp [h',hh]

def slide (a b : Nat) (x : V) : V := pick (sgn a b) (r a b x)
theorem slin (a b : Nat) : Linear (slide a b) := by
  constructor
  · intro x y; simp only [slide,(rlin a b).1,vpass]
  · intro x; simp only [slide,(rlin a b).2,vneg]
theorem slide_rev {a b : Nat} (h : a ≠ b) (x : V) :
    slide b a (slide a b x) = x := by
  unfold slide
  rw [(rlin b a).pick, vflip, r_rev h, sgn_rev h]
  cases sgn a b <;> exact vnn x
theorem slide_src (a b : Nat) (x : V) : slide a b (e a x) = e b (slide a b x) := by
  simp only [slide, r_src, e_pick]
theorem slide_dst {a b : Nat} (h : a ≠ b) (x : V) :
    slide a b (e b x) = -e a (slide a b x) := by
  simp only [slide,r_dst h,e_pick,vneg]
theorem slide_else {a b i : Nat} (ha : a ≠ i) (hb : b ≠ i) (x : V) :
    slide a b (e i x) = e i (slide a b x) := by
  simp only [slide,r_else ha hb,e_pick]

theorem slide_comm {a b c d : Nat}
    (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (x : V) :
    slide a b (slide c d x) = slide c d (slide a b x) := by
  unfold slide r
  change slide a b (pick (sgn c d) (x + e d (e c x))) =
    pick (sgn c d) (slide a b x + e d (e c (slide a b x)))
  rw [(slin a b).pick, (slin a b).1, slide_else had hbd, slide_else hac hbc]

def move (m : Move) : Op := slide m.1 m.2

def spin (w : List Move) (x : V) : V := w.foldl (fun y m => move m y) x
@[simp] theorem spin_nil (x : V) : spin [] x = x := rfl
theorem spin_cons (m : Move) (w : List Move) (x : V) :
    spin (m::w) x = spin w (move m x) := rfl
theorem spin_app (u v : List Move) (x : V) : spin (u++v) x = spin v (spin u x) :=
  List.foldl_append
theorem spin_lin (w : List Move) : Linear (spin w) := by
  induction w with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | cons m w ih => exact Linear.compose ih (slin m.1 m.2)

def Proper (w : List Move) := ∀ m ∈ w, m.1 ≠ m.2

theorem back {w : List Move} (hw : Proper w) (x : V) :
    spin (undo w) (spin w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih =>
    have hw' : Proper w := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have h : m.1 ≠ m.2 := hw m (List.mem_cons_self ..)
    rw [show undo (m::w) = undo w ++ [m.swap] by simp [undo], spin_app, spin_cons m w, ih hw']
    exact slide_rev h x

theorem forth {w : List Move} (hw : Proper w) (x : V) :
    spin w (spin (undo w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih =>
    have hw' : Proper w := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have h : m.1 ≠ m.2 := hw m (List.mem_cons_self ..)
    rw [show undo (m::w) = undo w ++ [m.swap] by simp [undo], spin_cons, spin_app]
    change spin w (slide m.1 m.2 (slide m.2 m.1 (spin (undo w) x))) = x
    rw [slide_rev h.symm,ih hw']

end FourByFour.Spin
end FileSlides

/- Volume.lean -/
section FileVolume
/- Volume and the transport of named tiles and unnamed holes. -/
namespace FourByFour.Spin

def prod : Board → Op
  | [] => id
  | i::l => e i ∘ prod l

theorem prod_lin (l : Board) : Linear (prod l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | cons i l ih =>
    exact Linear.compose (f := e i) (g := prod l) ⟨e_add i,e_neg i⟩ ih

theorem prod_app (l t : Board) (x : V) : prod (l++t) x = prod l (prod t x) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (e i) ih

theorem prod_inj (l : Board) {x y : V} (h : prod l x = prod l y) : x = y := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    apply ih
    change e i (prod l x) = e i (prod l y) at h
    simpa only [ee] using congrArg (e i) h

def parity (i : Nat) : Board → Bool
  | [] => false
  | j::l => (j != i) ^^ parity i l

theorem through (l : Board) (i : Nat) (x : V) :
    prod l (e i x) = pick (parity i l) (e i (prod l x)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [prod, Function.comp_apply,parity,ih,e_pick]
    by_cases h : j = i
    · subst j; simp only [bne_self_eq_false, Bool.false_xor]
    · rw [anti h]
      cases parity i l <;> simp [pick] <;> simp [h]

def sites := start ++ holeStart

theorem parity_all : (List.range 16).all (fun i => parity i sites) = true := by decide +kernel
theorem site_neg {i : Nat} (hi : i < 16) (x : V) : prod sites (e i x) = -e i (prod sites x) := by
  rw [through, List.all_eq_true.mp parity_all i (List.mem_range.mpr hi)]
  rfl

theorem vol_slide {a b : Nat} (ha : a < 16) (hb : b < 16) (x : V) :
    slide a b (prod sites x) = prod sites (slide a b x) := by
  unfold slide r
  rw [(prod_lin sites).pick, (prod_lin sites).1, site_neg hb, site_neg ha, e_neg, vnn]

def Legal (w : List Move) := ∀ m ∈ w, adjacent m.1 m.2 = true
theorem adj_data {a b : Nat} (h : adjacent a b = true) :
    a < 16 ∧ b < 16 ∧ a ≠ b ∧ (a%4+a/4)%2 ≠ (b%4+b/4)%2 := by
  simp [adjacent] at h
  omega

theorem Legal.proper {w : List Move} (hw : Legal w) : Proper w :=
  fun _ hm => (adj_data (hw _ hm)).2.2.1
theorem Legal.tail {m : Move} {w : List Move} (hw : Legal (m::w)) : Legal w :=
  fun _ hm => hw _ (List.mem_cons_of_mem _ hm)
theorem vol_path {w : List Move} (hw : Legal w) (x : V) :
    spin w (prod sites x) = prod sites (spin w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨ha,hb,_⟩ := adj_data (hw m (List.mem_cons_self ..))
    rw [spin_cons,move,vol_slide ha hb, ih hw.tail]
    rfl

theorem play_cons {s t : Board} {m : Move} {w : List Move}
    (hw : play s (m::w) = some t) :
    adjacent m.1 m.2 = true ∧ m.1 ∈ s ∧ m.2 ∉ s ∧ play (s.map (jump m)) w = some t := by
  rw [play] at hw
  split at hw
  · rename_i h
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', Bool.eq_false_iff] at h
    exact ⟨h.1.1,h.1.2,fun hx => h.2 (List.contains_iff_mem.mpr hx),hw⟩
  · contradiction

theorem play_legal {s t : Board} {w : List Move} (hw : play s w = some t) : Legal w := by
  induction w generalizing s with
  | nil => exact fun _ h => False.elim (by simp at h)
  | cons m w ih =>
    obtain ⟨a,_,_,b⟩ := play_cons hw
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact a
    · exact ih b _ hu

theorem prod_slide (s : Board) {a b : Nat} (hb : b ∉ s) (x : V) :
    slide a b (prod s x) = prod (s.map (jump (a,b))) (slide a b x) := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at hb
    simp only [prod,Function.comp_apply,List.map_cons]
    by_cases hi : a=i
    · subst a
      rw [slide_src, ih hb.2]
      simp [jump]
    · rw [slide_else hi hb.1, ih hb.2]
      simp [jump, Ne.symm hi]

theorem prod_play {s t : Board} {w : List Move} (hw : play s w = some t) (x : V) :
    spin w (prod s x) = prod t (spin w x) := by
  induction w generalizing s x with
  | nil => simp [play] at hw; subst t; rfl
  | cons m w ih =>
    obtain ⟨_,_,b,r⟩ := play_cons hw
    rw [spin_cons, move, prod_slide s b, ih r]
    rfl

def Closed (w : List Move) : Prop := play start w = some start

theorem vol_holes {w : List Move} (hw : Closed w) (x : V) :
    spin w (prod holeStart x) = prod holeStart (spin w x) := by
  have h := vol_path (play_legal hw) x
  unfold sites at h
  rw [prod_app,prod_app, prod_play hw] at h
  exact prod_inj start h

end FourByFour.Spin
end FileVolume

/- Transport.lean -/
section FileTransport
/- Transport of individual axes, including the checkerboard signs of the holes. -/
namespace FourByFour.Spin

theorem play_map {w : List Move} {s t : Board} (hw : play s w = some t) :
    s.map (fun i => trace i w) = t := by
  induction w generalizing s with
  | nil =>
    simp [play] at hw
    subst t
    exact List.map_id _
  | cons m w ih =>
    have r := ih (play_cons hw).2.2.2
    rw [List.map_map] at r
    exact r

theorem tiled {s t : Board} {w : List Move} (hw : play s w = some t)
    {i : Nat} (hi : i ∈ s) (x : V) : spin w (e i x) = e (trace i w) (spin w x) := by
  induction w generalizing i s x with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨_,_,hb,hh⟩ := play_cons hw
    have hj : jump m i ∈ s.map (jump m) := List.mem_map_of_mem hi
    change spin w (slide m.1 m.2 (e i x)) =
      e (trace (jump m i) w) (spin w (slide m.1 m.2 x))
    rw [← ih hh hj]
    by_cases h : m.1=i
    · subst i; rw [slide_src]; simp [jump]
    · have g : m.2 ≠ i := by intro he; exact hb (he.symm ▸ hi)
      rw [slide_else h g]; simp [jump, Ne.symm h]

theorem fixed {w : List Move} (hw : Closed w) {i : Nat} (hi : i ∈ start) (x : V) :
    spin w (e i x) = e i (spin w x) := by
  have h : start.map (fun k => trace k w) = start.map id := by
    rw [List.map_id]; exact play_map hw
  have ht : trace i w = i := List.map_eq_map_iff.mp h i hi
  rw [tiled hw hi,ht]

def color (i : Nat) : Bool := (i%4+i/4)%2 == 1
def f (i : Nat) (x : V) : V := pick (color i) (e i x)
theorem f_add (i : Nat) : Linear (f i) := by
  constructor
  · intro a b; simp only [f,e_add,vpass]
  · intro a; simp only [f,e_neg,vneg]

def dest (w : List Move) (i : Nat) := trace i (w.map Prod.swap)

theorem free_step {a b i : Nat} {s : Board}
    (ha : a ∈ s) (hb : b ∉ s) (hi : i ∉ s) : jump (b,a) i ∉ s.map (jump (a,b)) := by
  have hg : i ≠ a := fun h => hi (h.symm ▸ ha)
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  intro h
  obtain ⟨u,hu,he⟩ := List.mem_map.mp h
  simp only [jump,beq_iff_eq] at he
  split at he <;> split at he <;> grind

theorem free_slide {a b i : Nat} (h : adjacent a b = true) (hi : a ≠ i) (x : V) :
    slide a b (f i x) = f (jump (b,a) i) (slide a b x) := by
  obtain ⟨_,_,hab,hc⟩ := adj_data h
  unfold f
  rw [(slin a b).pick]
  by_cases hbi : b=i
  · subst i
    have he : color a = !color b := by
      unfold color
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      simp only [Ne,beq_iff_eq]
      omega
    rw [slide_dst hab,vneg,show jump (b,a) b = a by simp [jump],he, vtoggle]
  · rw [slide_else hi hbi]
    simp [jump,Ne.symm hbi]

theorem free_path {s t : Board} {w : List Move} (hw : play s w = some t)
    {i : Nat} (hi : i ∉ s) (hi' : i < 16) :
    dest w i ∉ t ∧ dest w i < 16 ∧
    (∀ x, spin w (f i x) = f (dest w i) (spin w x)) := by
  induction w generalizing s i with
  | nil => simp [play] at hw; subst t; exact ⟨hi,hi',fun _ => rfl⟩
  | cons m w ih =>
    obtain ⟨a,b,c,d⟩ := play_cons hw
    have hi₁ : m.1 ≠ i := fun h => hi (h ▸ b)
    have hi₂ : jump (m.2,m.1) i < 16 := by
      unfold jump
      split
      · exact (adj_data a).1
      · exact hi'
    obtain ⟨l,u,tr⟩ := ih d (free_step b c hi) hi₂
    refine ⟨l,u,fun x => ?_⟩
    rw [spin_cons,move,free_slide a hi₁,tr]
    rfl

theorem dest_mem {w : List Move} (hw : Closed w) {i : Nat} (hi : i ∈ holeStart) :
    dest w i ∈ holeStart := by
  have h0 : i ∉ start ∧ i < 16 := by
    simp [holeStart] at hi
    rcases hi with rfl|rfl|rfl <;> decide
  obtain ⟨ha,hb,_⟩ := free_path hw h0.1 h0.2
  simp [holeStart]
  simp [start] at ha
  omega

theorem hole_inj {s t : Board} {w : List Move} (hw : play s w = some t)
    {i j : Nat} (hi : i ∉ s) (hj : j ∉ s) (hd : i ≠ j) : dest w i ≠ dest w j := by
  induction w generalizing s i j with
  | nil => exact hd
  | cons m w ih =>
    obtain ⟨_,a,b,r⟩ := play_cons hw
    apply ih r (free_step a b hi) (free_step a b hj)
    have h1 : m.1 ≠ i := fun h => hi (h ▸ a)
    have h2 : m.1 ≠ j := fun h => hj (h ▸ a)
    simp only [jump, beq_iff_eq]
    split <;> split <;> grind

theorem carried {w : List Move} (hw : Closed w) {i : Nat} (hi : i ∈ holeStart) (x : V) :
    spin w (f i x) = f (dest w i) (spin w x) := by
  have h0 : i ∉ start ∧ i < 16 := by
    simp [holeStart] at hi; rcases hi with rfl|rfl|rfl <;> decide
  exact (free_path hw h0.1 h0.2).2.2 x

end FourByFour.Spin
end FileTransport

/- Cyclic.lean -/
section FileCyclic
/- A closed named-tile path permutes the three holes cyclically.
   No enumeration of the unbounded space of loops is used. -/
namespace FourByFour.Spin

def triple (a b c : Nat) (x : V) := f a (f b (f c x))
theorem triple_eq (x : V) : triple 4 5 6 x = prod holeStart x := by
  change -e 4 (e 5 (-e 6 x)) = e 4 (e 5 (e 6 x))
  rw [e_neg,e_neg,vnn]

theorem neg_swap {a b : Nat} (h : a ≠ b) (x : V) : f a (f b x) = -f b (f a x) := by
  simp only [f,e_pick, vflip]
  rw [anti h, vneg, Bool.xor_comm]

theorem triple_bad_1 (x : V) : triple 4 6 5 x = -triple 4 5 6 x := by
  unfold triple
  rw [neg_swap (a:=6) (b:=5) (by decide), (f_add 4).2]
theorem triple_bad_2 (x : V) : triple 5 4 6 x = -triple 4 5 6 x :=
  neg_swap (by decide : 5 ≠ 4) (f 6 x)
theorem triple_bad_3 (x : V) : triple 6 5 4 x = -triple 4 5 6 x := by
  unfold triple
  rw [neg_swap (a:=6) (b:=5) (by decide), neg_swap (a:=6) (b:=4) (by decide),
    (f_add 5).2,vnn,neg_swap (a:=5) (b:=4) (by decide)]

theorem nonneg : ¬ ∀ x, triple 4 5 6 x = -triple 4 5 6 x := by
  intro h
  have eq := h (fun _ => Tri.p)
  rw [triple_eq, ← (prod_lin holeStart).2] at eq
  have hh := congrFun (prod_inj _ eq) 0
  exact (by decide : Tri.p ≠ -Tri.p) hh

def Slots (w : List Move) (i j k : Nat) : Prop :=
  dest w 4 = i ∧ dest w 5 = j ∧ dest w 6 = k

theorem slots_all {w : List Move} (hw : Closed w) :
    (Slots w 4 5 6 ∨ Slots w 5 6 4 ∨ Slots w 6 4 5) ∨
    (Slots w 4 6 5 ∨ Slots w 5 4 6 ∨ Slots w 6 5 4) := by
  have a := dest_mem hw (show 4 ∈ holeStart by decide)
  have b := dest_mem hw (show 5 ∈ holeStart by decide)
  have c := dest_mem hw (show 6 ∈ holeStart by decide)
  have ab := hole_inj hw (by decide) (by decide) (by decide : 4 ≠ 5)
  have ac := hole_inj hw (by decide) (by decide) (by decide : 4 ≠ 6)
  have bc := hole_inj hw (by decide) (by decide) (by decide : 5 ≠ 6)
  unfold Slots
  suffices check : ∀ i j k : Nat, i ∈ holeStart → j ∈ holeStart → k ∈ holeStart →
      i ≠ j → i ≠ k → j ≠ k →
      ((i = 4 ∧ j = 5 ∧ k = 6) ∨ (i = 5 ∧ j = 6 ∧ k = 4) ∨ (i = 6 ∧ j = 4 ∧ k = 5)) ∨
      ((i = 4 ∧ j = 6 ∧ k = 5) ∨ (i = 5 ∧ j = 4 ∧ k = 6) ∨ (i = 6 ∧ j = 5 ∧ k = 4)) by
    exact check _ _ _ a b c ab ac bc
  intro i j k hi hj hk
  simp [holeStart] at hi hj hk
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> decide

theorem cyclic {w : List Move} (hw : Closed w) :
    Slots w 4 5 6 ∨ Slots w 5 6 4 ∨ Slots w 6 4 5 := by
  rcases slots_all hw with h|h
  · exact h
  exfalso
  apply nonneg
  intro x
  have key (z : V) :
      triple 4 5 6 (spin w z) = triple (dest w 4) (dest w 5) (dest w 6) (spin w z) := by
    rw [triple_eq, ← vol_holes hw, ← triple_eq]
    unfold triple
    rw [carried hw (by decide : 4 ∈ holeStart),
        carried hw (by decide : 5 ∈ holeStart),carried hw (by decide : 6 ∈ holeStart)]
  have t := key (spin (undo w) x)
  rw [forth (play_legal hw).proper] at t
  refine t.trans ?_
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c]
  · exact triple_bad_1 x
  · exact triple_bad_2 x
  · exact triple_bad_3 x

theorem play_append {s t : Board} {u : List Move} (hu : play s u = some t) (v : List Move) :
    play s (u++v) = play t v := by
  induction u generalizing s with
  | nil => simp [play] at hu; subst t; rfl
  | cons m u ih =>
    rw [play] at hu
    rw [List.cons_append, play]
    split at hu
    · rename_i a
      rw [ite_eq_left a]
      exact ih hu
    · contradiction
theorem Closed.append {u v : List Move} (hu : Closed u) (hv : Closed v) : Closed (u++v) :=
  (play_append hu v).trans hv
theorem dest_append (u v : List Move) (i : Nat) : dest (u++v) i = dest v (dest u i) := by
  simp only [dest,trace,List.map_append,List.foldl_append]

theorem fixed_all {u : List Move} (hu : Closed u) (hs : Slots u 4 5 6)
    {i : Nat} (hi : i < 16) (x : V) : spin u (e i x) = e i (spin u x) := by
  by_cases h : i ∈ start
  · exact fixed hu h x
  have hg : i ∈ holeStart := by simp [start] at h; simp [holeStart]; omega
  have he : dest u i = i := by
    obtain ⟨a,b,c⟩ := hs
    simp [holeStart] at hg
    rcases hg with rfl|rfl|rfl <;> assumption
  have hh := carried hu hg x
  rw [he] at hh
  unfold f at hh
  rw [(spin_lin _).pick] at hh
  cases hc : color i with
  | false => rw [hc] at hh; exact hh
  | true =>
    rw [hc] at hh
    change -_ = -_ at hh
    simpa only [vnn] using congrArg (fun y : V => -y) hh

theorem central {u v : List Move} (hu : Closed u) (hs : Slots u 4 5 6)
    (hv : Legal v) (x : V) : spin u (spin v x) = spin v (spin u x) := by
  induction v generalizing x with
  | nil => rfl
  | cons m v ih =>
    obtain ⟨ha,hb,_⟩ := adj_data (hv m (List.mem_cons_self ..))
    rw [spin_cons, spin_cons m v (spin u x), ih hv.tail]
    simp only [move,slide,r,(spin_lin u).pick,(spin_lin u).1,fixed_all hu hs ha,fixed_all hu hs hb]

theorem cancel_spin {u : List Move} (hu : Proper u) {x y : V} (h : spin u x = spin u y) :
    x = y := by simpa only [back hu] using congrArg (spin (undo u)) h

theorem combine {u v : List Move} (hu : Closed u) (hv : Closed v) (hu' : ¬ Slots u 4 5 6)
    (hv' : ¬ Slots v 4 5 6) : Slots (v++u) 4 5 6 ∨ Slots ((v++u)++u) 4 5 6 := by
  rcases (cyclic hu).resolve_left hu' with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases (cyclic hv).resolve_left hv' with ⟨d,f',g⟩|⟨d,f',g⟩ <;>
    simp only [Slots,dest_append,d,f',g,a,b,c] <;> simp

/-- The full, unbounded family of closed paths acts by commuting operators. -/
theorem pure_comm {u v : List Move} (hu : Closed u) (hv : Closed v) (x : V) :
    spin u (spin v x) = spin v (spin u x) := by
  by_cases hu' : Slots u 4 5 6
  · exact central hu hu' (play_legal hv) x
  by_cases hv' : Slots v 4 5 6
  · exact (central hv hv' (play_legal hu) x).symm
  rcases combine hu hv hu' hv' with h|h
  · apply cancel_spin (play_legal hu).proper
    have t := (central (hv.append hu) h (play_legal hu) x).symm
    simpa only [spin_app] using t
  · apply cancel_spin (play_legal hu).proper
    apply cancel_spin (play_legal hu).proper
    have t := (central ((hv.append hu).append hu) h (play_legal hu) x).symm
    simpa only [spin_app] using t

#print axioms pure_comm
end FourByFour.Spin
end FileCyclic

/- Faces.lean -/
section FileFaces
/- The relation around a face with three vacant corners. -/
namespace FourByFour.Spin

def lap (a b c d : Nat) : List Move := [(a,b),(b,c),(c,d),(d,a)]
def raw4 (a b c d : Nat) (x : V) := r d a (r c d (r b c (r a b x)))

def flag (a b c d : Nat) : Bool :=
  sgn a b ^^ (sgn b c ^^ (sgn c d ^^ sgn d a))

theorem lap_formula (a b c d : Nat) (x : V) :
    spin (lap a b c d) x = pick (flag a b c d) (raw4 a b c d x) := by
  simp only [lap,spin_cons,move,spin_nil,slide, (rlin _ _).pick, vflip,raw4,flag]
  congr 1
  generalize sgn a b = i; generalize sgn b c = j; generalize sgn c d = k; generalize sgn d a = l
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem sandwich {a b c : Nat} (h : a ≠ b) (g : a ≠ c) (x : V) :
    e a (e b (e c (e a x))) = e b (e c x) := by
  rw [anti h, anti g,ee,e_neg,vnn]

theorem wrap {a b c d : Nat} (h : a ≠ b) (g : a ≠ c) (t : a ≠ d) (x : V) :
    e a (e b (e c (e d x))) = -e b (e c (e d (e a x))) := by
  rw [anti h,anti g,anti t,e_neg,e_neg,vnn,e_neg]

theorem sum4 (x y z p : V) :
    ((x+y)+(z+p)) + ((-p+z)+(-y+x)) = -(x+z) := by
  rw [vcomm (-p+z) (-y+x),shuffle,vcomm (-y) x,vcomm (-p) z, shuffle x y x, shuffle z p z]
  simp

theorem sum8 (x y z p q u v w : V) :
    ((x+y)+(z+p)) + ((q+u)+(v+w)) +
    (((-w+v)+(-u+q)) + ((-p+z)+(-y+x))) = -((x+z)+(q+v)) := by
  rw [vcomm ((-w+v)+(-u+q)),shuffle,sum4,sum4]
  simp

theorem raw4_eq {a b c d : Nat} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (x : V) :
    raw4 a b c d x = -((x+e c (e b x))+(e d (e c x)+e d (e b x))) := by
  unfold raw4 r
  simp only [e_add,ee]
  rw [wrap ad ac ab, sandwich ad ab, sandwich ad ac, sandwich ac ab, anti ab x, anti ac x, anti ad x]
  exact sum8 _ _ _ _ _ _ _ _

structure Face (a b c d : Nat) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  neg : flag a b c d = true

theorem Face.reverse {a b c d : Nat} (h : Face a b c d) : Face a d c b := by
  refine ⟨h.ad,h.ac,h.ab,Ne.symm h.cd,Ne.symm h.bd,Ne.symm h.bc,?_⟩
  have hn := h.neg
  unfold flag at *
  rw [sgn_rev (Ne.symm h.ad),sgn_rev h.cd,sgn_rev h.bc,sgn_rev h.ab]
  generalize sgn a b = i at *; generalize sgn b c = j at *
  generalize sgn c d = k at *; generalize sgn d a = l at *
  cases i <;> cases j <;> cases k <;> cases l <;> first | rfl | contradiction

theorem Face.cycle {a b c d : Nat} (h : Face a b c d) : Face b c d a := by
  refine ⟨h.bc,h.bd,Ne.symm h.ab,h.cd,Ne.symm h.ac,Ne.symm h.ad,?_⟩
  have hn := h.neg
  unfold flag at *
  rw [Bool.xor_comm (sgn a b)] at hn
  simpa only [Bool.xor_assoc] using hn

/-- Every unit grid face, and hence each of its eight readings, is covered. -/
theorem unit_face (i : Nat) (hi : i < 12) (hj : i%4 < 3) :
    Face i (i+1) (i+5) (i+4) := by
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have ht : (List.range 12).all (fun j => !decide (j%4 < 3) ||
      flag j (j+1) (j+5) (j+4)) = true := by decide +kernel
  simpa [hj] using List.all_eq_true.mp ht i (List.mem_range.mpr hi)

theorem signed4 {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a b c d) x = (x+e c (e b x))+(e d (e c x)+e d (e b x)) := by
  rw [lap_formula,h.neg,raw4_eq h.ab h.ac h.ad]
  exact vnn _

theorem inverse_sum {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a b c d) x + spin (lap a d c b) x = -x := by
  rw [signed4 h,signed4 h.reverse,anti h.cd,anti h.bc,anti h.bd]
  rw [shuffle,shuffle x _ x,shuffle (e d _) (e d _) (-e c _),double]
  simp
  rw [vassoc (-x),vcomm (e d _) (-e c _), shuffle (e c _) _ (-e c _) _,vcan]
  rw [vcomm (-e d _),vcan,vzero,vzero]

theorem lap_inverse {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a d c b) (spin (lap a b c d) x) = x := by
  have hh : Proper (lap a b c d) := by
    intro m hm
    simp [lap] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact h.ab
    · exact h.bc
    · exact h.cd
    · exact Ne.symm h.ad
  exact back hh x

theorem lap_square {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a b c d) (spin (lap a b c d) x) = -spin (lap a b c d) x + -x := by
  have v := inverse_sum h (spin (lap a b c d) x)
  rw [lap_inverse h] at v
  rw [← v,vassoc,vcan,vzero]

def cube (w : List Move) (x : V) := spin w (spin w (spin w x))
theorem face_cube {a b c d : Nat} (h : Face a b c d) (x : V) : cube (lap a b c d) x = x := by
  rw [cube,lap_square h,lap_square h, vnadd,vnn,vnn,vcomm (spin _ _), vassoc,vcan,vzero]

#print axioms face_cube

end FourByFour.Spin
end FileFaces

/- Crossings.lean -/
section FileCrossings
/- Elementary lemmas for transporting a loop and its crossing counts. -/
namespace FourByFour
open Spin

theorem adj_back {a b : Nat} (h : adjacent a b = true) : adjacent b a = true := by
  simp [adjacent] at *
  omega

@[simp] theorem trace_nil (x : Nat) : trace x [] = x := rfl
theorem trace_cons (x : Nat) (m : Move) (w : List Move) : trace x (m::w) = trace (jump m x) w := rfl
theorem trace_app (i : Nat) (u v : List Move) : trace i (u++v) = trace (trace i u) v :=
  List.foldl_append

theorem turns_cons (x y : Nat) (m : Move) (w : List Move) :
    turns x y (m::w) = cross x y (jump m x) (jump m y) + turns (jump m x) (jump m y) w := rfl
theorem turns_app (x y : Nat) (u v : List Move) :
    turns x y (u++v) = turns x y u + turns (trace x u) (trace y u) v := by
  induction u generalizing x y with
  | nil => simp [turns]
  | cons m u ih => rw [List.cons_append,turns_cons,turns_cons,ih,trace_cons,trace_cons,Int.add_assoc]

theorem closed_trace {w : List Move} (h : Closed w) {i : Nat} (hi : i ∈ start) :
    trace i w = i := by
  have he : start.map (fun j => trace j w) = start.map id := by
    rw [List.map_id]; exact play_map h
  exact List.map_eq_map_iff.mp he i hi
theorem trace_mem {w : List Move} {s t : Board} (h : play s w = some t)
    {i : Nat} (hi : i ∈ s) : trace i w ∈ t := by
  rw [← play_map h]
  exact List.mem_map_of_mem (f:= fun j => trace j w) hi

theorem jump_back {i : Nat} {m : Move} (hi : i ≠ m.2) : jump m.swap (jump m i) = i := by
  simp [jump]
  split <;> simp_all

theorem undo_cons (m : Move) (w : List Move) : undo (m::w) = undo w ++ [m.swap] := by simp [undo]

theorem trace_back {w : List Move} {s t : Board} (h : play s w = some t) {i : Nat} (hi : i ∈ s) :
    trace (trace i w) (undo w) = i := by
  induction w generalizing s i with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨_,_,hn,ht⟩ := play_cons h
    have hj : jump m i ∈ s.map (jump m) := List.mem_map_of_mem hi
    rw [undo_cons,trace_app,trace_cons i m,ih ht hj]
    exact jump_back (fun he => hn (he ▸ hi))

theorem trace_inj {w : List Move} {s t : Board} (h : play s w = some t)
    {i j : Nat} (hi : i ∈ s) (hj : j ∈ s) (he : trace i w = trace j w) : i = j := by
  rw [← trace_back h hi, he, trace_back h hj]

theorem undo_play {w : List Move} {s t : Board} (h : play s w = some t) :
    play t (undo w) = some s := by
  induction w generalizing s with
  | nil => simp [play] at h; subst t; rfl
  | cons m w ih =>
    obtain ⟨a,b,c,f⟩ := play_cons h
    have hd := (adj_data a).2.2.1
    have hab : m.2 ∈ s.map (jump m) := List.mem_map.mpr ⟨m.1,b,by simp [jump]⟩
    have hba : m.1 ∉ s.map (jump m) := by
      intro hh
      obtain ⟨i,_,he⟩ := List.mem_map.mp hh
      simp [jump] at he
      split at he <;> grind
    have hr : (s.map (jump m)).map (jump m.swap) = s := by
      rw [List.map_map]
      apply Eq.trans _ (List.map_id s)
      apply List.map_eq_map_iff.mpr
      exact fun i hi => jump_back (fun he => c (he ▸ hi))
    rw [undo_cons,play_append (ih f),play]
    apply (ite_eq_left (by
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', Bool.eq_false_iff]
      exact ⟨⟨adj_back a,hab⟩,fun hg => hba (List.contains_iff_mem.mp hg)⟩)).trans
    rw [hr]; rfl

theorem cross_reverse {a b : Nat} (h : adjacent a b = true) (x y : Nat) :
    cross (jump (a,b) x) (jump (a,b) y) x y = -cross x y (jump (a,b) x) (jump (a,b) y) := by
  by_cases hrow : a/4 = b/4
  · have eq (k : Nat) : (jump (a,b) k)/4 = k/4 := by
      simp only [jump,beq_iff_eq]
      split <;> omega
    simp only [cross,eq]
    repeat' first | split | omega
  · have col : a%4 = b%4 := by simp [adjacent] at h; omega
    have eq (k : Nat) : (jump (a,b) k)%4 = k%4 := by
      simp only [jump,beq_iff_eq]
      split <;> omega
    simp only [cross,eq]
    repeat' first | split | omega

theorem turns_back {w : List Move} {s t : Board} (h : play s w = some t)
    {i j : Nat} (hi : i ∈ s) (hj : j ∈ s) :
    turns (trace i w) (trace j w) (undo w) = -turns i j w := by
  induction w generalizing s i j with
  | nil => simp [undo,turns]
  | cons m w ih =>
    obtain ⟨ha,_,hn,ht⟩ := play_cons h
    have hx : jump m i ∈ s.map (jump m) := List.mem_map_of_mem hi
    have hy : jump m j ∈ s.map (jump m) := List.mem_map_of_mem hj
    rw [undo_cons,turns_app,trace_cons,trace_cons,trace_back ht hx,trace_back ht hy,
      ih ht hx hy,turns_cons,turns_cons,turns,jump_back (fun he => hn (he ▸ hi)),jump_back (fun he => hn (he ▸ hj))]
    have hr : cross (jump m i) (jump m j) i j = -cross i j (jump m i) (jump m j) :=
      cross_reverse ha i j
    rw [hr]
    omega

end FourByFour
end FileCrossings

/- AbelianPath.lean -/
section FileAbelianPath
/- The abelian edge-loop relation. All elementary deformations are allowed
at arbitrary positions. Cutting the corners of a face is obtained by inserting
a full boundary and deleting backtracks. Products are written in time order. -/
namespace FourByFour.Spin

theorem cube_app {u v : List Move} (hu : Closed u) (hv : Closed v) (x : V) :
    cube (u++v) x = cube v (cube u x) := by
  simp only [cube,spin_app,pure_comm hu hv]

theorem same_action {u v : List Move} (he : ∀ y, spin u y = spin v y) (p q : List Move) (x : V) :
    cube (p ++ u ++ q) x = cube (p ++ v ++ q) x := by
  simp only [cube,spin_app,he]

theorem proper_part {p q : List Move} (hp : Proper (p++q)) : Proper p ∧ Proper q :=
  ⟨fun m h => hp m (List.mem_append.mpr (.inl h)),fun m h => hp m (List.mem_append.mpr (.inr h))⟩

theorem insert_trivial {p q c : List Move} (h : Closed (p++q)) (h' : Closed (p++c++q))
    (f : ∀ x, cube c x = x) (x : V) : cube (p++c++q) x = cube (p++q) x := by
  obtain ⟨hp,hq⟩ := proper_part (play_legal h).proper
  have hcomm (y : V) : spin c (spin p (spin q y)) = spin p (spin q (spin c y)) := by
    have he := pure_comm h' h (spin (undo p) y)
    simp only [spin_app,forth hp] at he
    exact cancel_spin hq he
  simp only [cube,spin_app, ← hcomm]
  unfold cube at f
  rw [f]

/-- H is the edge-loop relation used for the obstruction. H is allowed to
include extra invalid instances of cancellations and interchanges. This only
makes a non-equivalence result stronger. Loops in the face and abelian rules
are required to be named-tile loops. -/
inductive H : List Move → List Move → Prop
  | refl (u) : H u u
  | symm {u v} : H u v → H v u
  | trans {u v w} : H u v → H v w → H u w
  | cancel (p q : List Move) (a b : Nat) (hne : a ≠ b) :
      H (p++[(a,b),(b,a)]++q) (p++q)
  | disjoint (p q : List Move) (a b c d : Nat)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
      H (p++[(a,b),(c,d)]++q) (p++[(c,d),(a,b)]++q)
  | face (p q : List Move) (a b c d : Nat) (hf : Face a b c d)
      (h : Closed (p++q)) (h' : Closed (p++lap a b c d++q)) :
      H (p++lap a b c d++q) (p++q)
  | abelian {u v : List Move} (hu : Closed u) (hv : Closed v) : H (u++v) (v++u)
  | multiply {u v t s : List Move} (hu : Closed u) (hv : Closed v)
      (ht : Closed t) (hs : Closed s) : H u t → H v s → H (u++v) (t++s)

theorem invariant {u v : List Move} (he : H u v) (x : V) : cube u x = cube v x := by
  induction he generalizing x with
  | refl => rfl
  | symm _ ih => exact (ih x).symm
  | trans _ _ i j => exact (i x).trans (j x)
  | cancel p q a b h =>
    have e₁ : ∀ y, spin [(a,b),(b,a)] y = spin [] y := slide_rev h
    simpa only [List.append_nil] using same_action e₁ p q x
  | disjoint p q a b c d ac ad bc bd =>
    have e₁ : ∀ y, spin [(a,b),(c,d)] y = spin [(c,d),(a,b)] y :=
      fun y => (slide_comm ac bc ad bd y).symm
    exact same_action e₁ p q x
  | face p q a b c d hf h h' => exact insert_trivial h h' (face_cube hf) x
  | abelian hu hv =>
    unfold cube
    simp only [spin_app,pure_comm hu hv]
  | multiply hu hv ht hs _ _ i j =>
    rw [cube_app hu hv, cube_app ht hs, i,j]

#print axioms invariant
end FourByFour.Spin
end FileAbelianPath

/- Functional.lean -/
section FileFunctional
/- Exact evaluation by pulling a single coordinate back across the 48 slides.
   A signed list represents a linear functional. Matching terms cancel, or
   are replaced by their negative when their signs agree (2 = -1). -/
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
end FileFunctional

/- Obstruction.lean -/
section FileObstruction
/- The explicit certificate. The kernel reduces each small identity.
The only uses of the lists w1, ... are as intermediate exact equalities. -/
namespace FourByFour.Spin
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def w0 : Form := [(0,false)]
def w1 : Form := [(1056,false),(1088,false),(544,true),(576,true)]
def seg1 : List Move := [(9,5),(5,6),(10,9),(6,10)]
theorem pull1 : pull seg1 w0 = w1 := by decide +kernel

def w2 : Form := [(1074,true),(1026,true),(1073,false),(1025,false),(1106,true),(1122,true),(1105,false),(1121,false),(562,false),(514,false),(561,true),(513,true),(594,false),(610,false),(593,true),(609,true)]
def seg2 : List Move := [(0,4),(4,5),(1,0),(5,1)]
theorem pull2 : pull seg2 w1 = w2 := by decide +kernel

def w3 : Form := [(18,true),(66,false),(17,false),(65,true)]
def seg3 : List Move := [(10,6),(9,10),(6,5),(5,9)]
theorem pull3 : pull seg3 w2 = w3 := by decide +kernel

def w4 : Form := [(0,true),(48,false),(80,false),(96,false)]
def seg4 : List Move := [(1,5),(0,1),(5,4),(4,0)]
theorem pull4 : pull seg4 w3 = w4 := by decide +kernel

def w5 : Form := [(1040,false),(528,true),(1056,false),(544,true)]
def seg5 : List Move := [(9,5),(5,6),(10,9),(6,10)]
theorem pull5 : pull seg5 w4 = w5 := by decide +kernel

def w6 : Form := [(1026,false),(1025,true),(514,true),(513,false)]
def seg6 : List Move := [(0,4),(4,5),(1,0),(5,1)]
theorem pull6 : pull seg6 w5 = w6 := by decide +kernel

def w7 : Form := [(34,false),(66,false),(33,true),(65,true)]
def seg7 : List Move := [(10,6),(9,10),(6,5),(5,9)]
theorem pull7 : pull seg7 w6 = w7 := by decide +kernel

def w8 : Form := [(48,false),(0,false),(80,false),(96,false)]
def seg8 : List Move := [(1,5),(0,1),(5,4),(4,0)]
theorem pull8 : pull seg8 w7 = w8 := by decide +kernel

def w9 : Form := [(1040,false),(528,true),(1088,true),(576,false)]
def seg9 : List Move := [(9,5),(5,6),(10,9),(6,10)]
theorem pull9 : pull seg9 w8 = w9 := by decide +kernel

def w10 : Form := [(1026,true),(1074,false),(1025,false),(1073,true),(514,false),(562,true),(513,true),(561,false),(1106,false),(1122,false),(1105,true),(1121,true),(594,true),(610,true),(593,false),(609,false)]
def seg10 : List Move := [(0,4),(4,5),(1,0),(5,1)]
theorem pull10 : pull seg10 w9 = w10 := by decide +kernel

def w11 : Form := [(34,false),(18,false),(33,true),(17,true)]
def seg11 : List Move := [(10,6),(9,10),(6,5),(5,9)]
theorem pull11 : pull seg11 w10 = w11 := by decide +kernel

def w12 : Form := [(0,true)]
def seg12 : List Move := [(1,5),(0,1),(5,4),(4,0)]
theorem pull12 : pull seg12 w11 = w12 := by decide +kernel

theorem full : path ++ path ++ path = (seg12++seg11++seg10++seg9++seg8++seg7++seg6++seg5++seg4++seg3++seg2++seg1) := by decide +kernel
theorem all_steps : pull (path ++ path ++ path) w0 = [(0,true)] := by
  rw [full]
  simp only [pull_app,pull1,pull2,pull3,pull4,pull5,pull6,pull7,pull8,pull9,pull10,pull11,pull12]
  rfl

theorem detect (x : V) : cube path x 0 = -x 0 := by
  have h := dot_pull (path++path++path) w0 x
  rw [all_steps,spin_app,spin_app] at h
  change (-x 0) + Tri.z = (cube path x 0) + Tri.z at h
  have iz (a : Tri) : a + Tri.z = a := by cases a <;> rfl
  rw [iz,iz] at h
  exact h.symm

theorem detected : ¬ H path [] := by
  intro eq
  let y : V := fun _ => Tri.p
  have e := detect y
  rw [invariant eq] at e
  exact (by decide : Tri.p ≠ -Tri.p) e

theorem obstruction :
    path.length = 16 ∧ play start path = some start ∧
    (∀ i ∈ start, ∀ j ∈ start, i < j → turns i j path = 0) ∧ ¬ H path [] :=
  ⟨size_witness.2.1,legal_closed,fun _ hi _ hj h => winding_zero hi hj h,detected⟩

#print axioms all_steps
#print axioms obstruction
end FourByFour.Spin
end FileObstruction

/- StarWord.lean -/
section FileStarWord
/- The four arms of a single cross. Two labelled tiles shuttle through
   the vacant middle. There are no simultaneous moves. -/

namespace FourByFour.CrossWord
open FourByFour.Spin

def steps : List Move :=
  [(1,5),(5,6),(9,5),(5,4),(6,5),(5,1),(4,5),(5,9)]

theorem legal : play start steps=some start := by decide +kernel
theorem size : steps.length=8 := rfl

theorem holes : play holeStart (steps.map Prod.swap)=some [6,4,5] := by decide +kernel

theorem winding :
    (pairs start).all (fun p => turns p.1 p.2 steps==0)=true := by decide +kernel

theorem turns_zero {i j : Nat} (hi : i ∈ start) (hj : j ∈ start) (lt : i<j) :
    turns i j steps=0 :=
  eq_of_beq (List.all_eq_true.mp winding _
    (includesPair (by decide +kernel : start.Pairwise (· < ·)) hi hj lt))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
theorem pulled : pull (steps++steps++steps) [(0,false)]=[(0,true)] := by
  decide +kernel

theorem negative (x : V) : cube steps x 0= -x 0 := by
  have h := dot_pull (steps++steps++steps) [(0,false)] x
  rw [pulled,spin_app,spin_app] at h
  change (-x 0) + Tri.z = (cube steps x 0) + Tri.z at h
  have iz (a : Tri) : a + Tri.z = a := by cases a <;> rfl
  rw [iz,iz] at h
  exact h.symm

theorem blocked : ¬H steps [] := by
  intro eq
  let y : V := fun _ => Tri.p
  have e := negative y
  rw [invariant eq] at e
  exact (by decide : Tri.p ≠ -Tri.p) e

#print axioms blocked
end FourByFour.CrossWord
end FileStarWord
