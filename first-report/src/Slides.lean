/- Elementary transports. In characteristic three, the inverse of 1+e_b e_a
   is -(1+e_a e_b). Reversing an edge therefore flips its prefactor. -/
import SpinCore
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
