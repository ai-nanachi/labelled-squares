import Detector
noncomputable section

/- Original file Pin.lean -/
section FilePin
/- A second use of the elementary three-element module. Here we use
   a double cover of the rank permutation group, without hole labels.
   There is one extra axis 0. All rank axes are shifted by 1. -/
namespace FourByFour.Shadow
open FourByFour.Spin FourByFour.Strip FourByFour.Strip.Grp

structure Turn where
  f : Op
  g : Op
  front : ∀ x, f (g x)=x
  rear : ∀ x, g (f x)=x
  odd : ∀ x, f (-x)= -f x

namespace Turn
theorem equal {a b : Turn} (h : ∀ x, a.f x=b.f x) : a=b := by
  have k : a.g=b.g := by
    funext x
    exact (b.rear _).symm.trans (by rw [← h,a.front])
  have q := funext h
  cases a;cases b;congr

def product (a b : Turn) : Turn where
  f v := a.f (b.f v)
  g v := b.g (a.g v)
  front v := by rw [b.front,a.front]
  rear v := by rw [a.rear,b.rear]
  odd v := by rw [b.odd,a.odd]

def inv (a : Turn) : Turn where
  f := a.g
  g := a.f
  front := a.rear
  rear := a.front
  odd v := by
    calc
      _ = a.g (-(a.f (a.g v))) := by rw [a.front]
      _ = -a.g v := by rw [← a.odd,a.rear]

instance : Grp Turn where
  one := ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  mul := product
  inv := inv
  assoc _ _ _ := equal (fun _ => rfl)
  left _ := equal (fun _ => rfl)
  right _ := equal (fun _ => rfl)
  linv t := equal t.rear
  rinv t := equal t.front

def minus : Turn := ⟨fun x => -x,fun x => -x,vnn,vnn,fun _ => rfl⟩
theorem neg2 : minus*minus=1 := equal vnn
theorem central (a : Turn) : minus*a=a*minus := equal (fun x => (a.odd x).symm)
theorem nontrivial : minus ≠ 1 := by
  intro h
  have k := congrArg (fun a : Turn => a.f (fun _ => Tri.p) 0) h
  exact (by decide : Tri.n ≠ Tri.p) k
end Turn

def b (i : Nat) (x : V) := e 0 (e (i+1) x)
theorem bneg (i : Nat) (x : V) : b i (-x)= -b i x := by simp only [b,e_neg]
theorem badd (i : Nat) (x y : V) : b i (x+y)=b i x+b i y := by simp only [b,e_add]
theorem bb (i : Nat) (x : V) : b i (b i x)= -x := by
  unfold b; rw [anti (show i+1≠0 by omega),e_neg,ee,ee]
theorem bb' {i j : Nat} (h : i≠j) (x : V) : b i (b j x)= -b j (b i x) := by
  unfold b
  rw [anti (show i+1≠0 by omega),anti (show j+1≠0 by omega),e_neg,ee,e_neg,ee,
    anti (show i+1≠j+1 by omega),vnn]

def r (i : Nat) (x : V) := b i x + -b (i+1) x
theorem rneg (i : Nat) (x : V) : r i (-x)= -r i x := by simp only [r,bneg,vnadd]
theorem radd (i : Nat) (x y : V) : r i (x+y)=r i x+r i y := by
  simp only [r,badd,vnadd];rw [shuffle]

theorem pass0 (i : Nat) (v : V) : r i (b i v) = -b (i+1) (r i v) := by
  simp only [r,badd,bneg,bb,vnadd,vnn];rw [vcomm]
theorem pass1 (i : Nat) (v : V) : r i (b (i+1) v) = -b i (r i v) := by
  simp only [r,badd,bneg,bb,vnadd,vnn];rw [vcomm]
theorem passOut {i k : Nat} (a : i≠k) (c : i+1≠k) (v : V) :
    r i (b k v)= -b k (r i v) := by
  simp only [r,badd,bneg,bb' a,bb' c,vnadd,vnn]

theorem twice (i : Nat) (v : V) : r i (r i v)=v := by
  calc
    _ = r i (b i v + -b (i+1) v) := rfl
    _ = v := by
      rw [radd,rneg];unfold r
      rw [bb,bb,bb' (show i+1≠i by omega),vnn,vnadd,vnn,vassoc,
        ← vassoc (b i (b (i+1) v)),vcan,vcomm (0:V),vzero,double,vnn]

def swap (i : Nat) : Turn := ⟨r i,r i,twice i,twice i,rneg i⟩
theorem single (i : Nat) : swap i*swap i=1 := Turn.equal (twice i)
theorem distance (i j : Nat) (h : i+1<j ∨ j+1<i) :
    swap i*swap j=Turn.minus*(swap j*swap i) := by
  apply Turn.equal
  intro v
  change r i (b j v + -b (j+1) v) = -(b j (r i v)+ -b (j+1) (r i v))
  rw [radd,rneg,passOut (by omega : i≠j) (by omega),
    passOut (by omega : i≠j+1) (by omega),vnadd]
theorem adjacent (i : Nat) : swap i*swap (i+1)*swap i=swap (i+1)*swap i*swap (i+1) := by
  apply Turn.equal
  intro x
  change r i (b (i+1) (r i x) + -b (i+2) (r i x)) =
    r (i+1) (b i (r (i+1) x) + -b (i+1) (r (i+1) x))
  rw [radd,rneg,pass1,passOut (by omega : i≠i+2) (by omega),twice,
    radd,rneg,passOut (by omega : i+1≠i) (by omega),pass0,twice]
end FourByFour.Shadow
end FilePin

/- Original file Tape.lean -/
section FileTape
/- A kernel-checked rewriting device for the signed adjacent lifts.
   The input tape specifies a position only. The legal move at that
   position, including the central sign, is computed here. -/
namespace FourByFour.Shadow
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Book
open Turn

abbrev Pack := Bool × List Nat
def tag (a : Bool) (x : Turn) := if a then minus*x else x
def meaning (x : Pack) := tag x.1 (Strip.value swap x.2)
def plus (x y : Pack) : Pack := (x.1 ^^ y.1,x.2++y.2)
def back (x : Pack) : Pack := (x.1,x.2.reverse)

theorem tag_tag (a b : Bool) (x : Turn) : tag a (tag b x)=tag (a ^^ b) x := by
  cases a <;> cases b <;> first | rfl | exact (assoc minus minus x).symm.trans ((congrArg (fun t => t*x) neg2).trans (left _))
theorem tag_l (b : Bool) (x y : Turn) : tag b x*y=tag b (x*y) := by
  cases b
  · rfl
  · exact assoc .. 
theorem tag_r (b : Bool) (x y : Turn) : x*tag b y=tag b (x*y) := by
  cases b
  · rfl
  · change x*(minus*y)=minus*(x*y)
    rw [← assoc,← central x,assoc]

theorem sum_ok (x y : Pack) : meaning (plus x y)=meaning x * meaning y := by
  simp only [meaning,plus,value_app,tag_l,tag_r,tag_tag,Bool.xor_comm]

theorem flip_word (w : Names) : Strip.value swap w.reverse=(Strip.value swap w)⁻¹ := by
  induction w with
  | nil => exact (inv_unique (left 1)).symm
  | cons i w h =>
    rw [List.reverse_cons,value_app,h,Strip.value,Strip.value,Strip.value,rev,right,inv_unique (single i)]

theorem back_ok (x : Pack) : meaning (back x)=(meaning x)⁻¹ := by
  simp only [meaning,back,flip_word]
  cases x.1
  · rfl
  · simp only [tag,ite_true,rev,inv_unique neg2,central]

def braidList (i j : Nat) (l : Names) : Pack :=
  if i=j then (false,l)
  else if i+1<j ∨ j+1<i then (true,j::i::l)
  else match l with
  | k::t => if k=i then (false,j::i::j::t) else (false,i::j::k::t)
  | [] => (false,[i,j])

theorem braidList_ok (i j : Nat) (l : Names) :
    Strip.value swap (i::j::l)=meaning (braidList i j l) := by
  unfold braidList
  split
  · rename_i e;subst j
    rw [Strip.value,Strip.value,← assoc,single,left];rfl
  · rename_i hn; split
    · rename_i h
      simp only [meaning,tag,ite_true,Strip.value]
      rw [← assoc,distance i j h,assoc,assoc]
    · rename_i h
      cases l with
      | nil => rfl
      | cons k t =>
        dsimp only
        split
        · rename_i e;subst k
          have r : swap i*swap j*swap i=swap j*swap i*swap j := by
            rcases (by omega : j=i+1 ∨ i=j+1) with a|a
            · rw [a,adjacent]
            · rw [a,adjacent]
          change Strip.value swap (i::j::i::t)=Strip.value swap (j::i::j::t)
          simp only [Strip.value,← assoc];rw [r]
        · rfl

def oneStep : Nat → Names → Pack
  | 0,i::j::l => braidList i j l
  | 0,x => (false,x)
  | k+1,i::l => let c := oneStep k l; (c.1,i::c.2)
  | _+1,[] => (false,[])

theorem step_val (k : Nat) (w : Names) :
    Strip.value swap w = meaning (oneStep k w) := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons i w =>
      cases w with
      | nil => rfl
      | cons j t => exact braidList_ok i j t
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons i t =>
      rw [Strip.value,ih t,oneStep]
      simp only [meaning,Strip.value,tag_r]

def tick (p : Pack) (i : Nat) : Pack :=
  let q := oneStep i p.2
  (p.1 ^^ q.1,q.2)
def run (p : Pack) (tape : Names) := tape.foldl tick p

theorem sound (p : Pack) (tape : Names) : meaning p=meaning (run p tape) := by
  induction tape generalizing p with
  | nil => rfl
  | cons i tape ih =>
    change _=meaning (run (tick p i) tape)
    rw [← ih]
    unfold meaning
    rw [step_val i p.2]
    simp only [meaning,tag_tag,tick]

def circuit (i : Nat) : Pack :=
  if i ∈ keys13 then
    let (g,p,q) := shape13 i
    let d := q-p
    (d%4==2 || (g==1 && d%2==1), (List.range d).map (p+·))
  else (false,[])

def equip (i : Nat) := meaning (circuit i)
def matchesCell (c : Cell) (d : Bool × Names) :=
  let l := plus (circuit c.1) (circuit c.2.1)
  let r := plus (circuit c.2.2.1) (circuit c.2.2.2)
  if d.1 then run r d.2 == l else run l d.2 == r

theorem proofCell {c : Cell} {d : Bool × Names} (h : matchesCell c d=true) : law equip c := by
  unfold law equip
  rw [← sum_ok,← sum_ok]
  simp only [matchesCell] at h
  split at h
  · exact ((sound _ d.2).trans (congrArg meaning (eq_of_beq h))).symm
  · exact (sound _ d.2).trans (congrArg meaning (eq_of_beq h))
end FourByFour.Shadow
end FileTape

/- Original file Shadow.lean -/
section FileShadow
/- One short tape for each of the 123 rank squares. The last three
   reductions measure the upper square, lower square, and overlap
   commutator in that order. -/
namespace FourByFour.Shadow
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Book
open Turn

def tapes : List (Bool × Names) := [
  (false,[2,0,2,1]),
  (false,[3,2,0,4,2,1]),
  (false,[3,2,0,4,2,1,4,3,2]),
  (false,[3,1,0]),
  (false,[3,1,0,3,2,1]),
  (false,[2,1,0,4,3,2,1,4,3,2,5,4,3,6,5,4]),
  (false,[3,2,1,0,3,2,1,4,3,2]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3,7,6,5,4,8,7,6,5]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3]),
  (false,[3,2,1,0,4,3,2,1]),
  (false,[4,3,2,0,5,4,2,1,6,4,3,2,6,5,4,3]),
  (false,[4,3,1,0,5,3,2,1]),
  (false,[4,2,1,0,4,3,2,1,6,5,4,3,2,6,5,4,3,7,6,5,4]),
  (false,[3,2,1,0,5,4,3,2,1,5,4,3,2]),
  (false,[3,2,1,0,5,4,3,2,1,5,4,3,2,6,5,4,3]),
  (false,[4,3,2,1,0]),
  (false,[4,3,2,1,0,4,3,2,1]),
  (false,[4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3,8,7,6,5,4,9,8,7,6,5]),
  (false,[4,3,2,1,0,5,4,3,2,1,6,5,4,3,2,7,6,5,4,3]),
  (false,[4,3,2,1,0,5,4,3,2,1]),
  (false,[5,3,2,1,0,5,4,3,2,1,7,6,5,4,3,2,7,6,5,4,3]),
  (false,[5,3,2,1,0,5,4,3,2,1,7,6,5,4,3,2,7,6,5,4,3,8,7,6,5,4]),
  (false,[4,3,2,1,0,6,5,4,3,2,1]),
  (false,[4,3,2,1,0,6,5,4,3,2,1,6,5,4,3,2]),
  (false,[5]),
  (false,[5,4,3,2,1,0]),
  (false,[5,4,3,2,1,0,6,5,4,3,2,1,7,6,5,4,3,2,8,7,6,5,4,3]),
  (false,[5,4,3,2,1,0,6,5,4,3,2,1,7,6,5,4,3,2,8,7,6,5,4,3,9,8,7,6,5,4]),
  (false,[5,4,3,2,1,0,6,5,4,3,2,1]),
  (false,[5,4,3,2,1,0,6,5,4,3,2,1,7,6,5,4,3,2]),
  (false,[5,4,3,2,1,0,6,5,4,3,2,1,7,6,5,4,3,2,8,7,6,5,4,3]),
  (false,[5,4,3,2,1,0]),
  (false,[5,4,3,2,1,0,6,5,4,3,2,1]),
  (false,[0]),
  (false,[1,0,1,2,3,4]),
  (false,[1,0,2,1]),
  (false,[1,0,2,1,3,2,4,3,5,4,6,5]),
  (false,[1,0,2,1,3,2,4,3]),
  (false,[1,0,2,1]),
  (false,[2,0,2,1]),
  (false,[1,0,3,2,1,3,2,4,3,5,4]),
  (false,[2,1,0,2,1,3,2]),
  (false,[2,1,0,2,1,3,2,4,3]),
  (false,[2,1,0,3,2,1,4,3,2,5,4,3,6,5,4,7,6,5]),
  (false,[2,1,0,3,2,1,4,3,2,5,4,3]),
  (false,[2,1,0,3,2,1]),
  (false,[2,1,0,4,3,2,1,4,3,2,5,4,3]),
  (false,[2,1,0,4,3,2,1,4,3,2,5,4,3,6,5,4]),
  (false,[3,2,1,0,3,2,1]),
  (false,[3,2,1,0,3,2,1,4,3,2]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3,7,6,5,4,8,7,6,5]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3,7,6,5,4]),
  (false,[3,2,1,0,4,3,2,1]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2]),
  (false,[3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3]),
  (false,[3,2,1,0]),
  (false,[3,2,1,0,4,3,2,1]),
  (false,[0]),
  (false,[0,1]),
  (false,[0,1,2,3,4,5]),
  (false,[0,1,2,3]),
  (false,[0,1]),
  (false,[1,0,1,2,3]),
  (false,[1,0,1,2,3,4]),
  (false,[1,0]),
  (false,[1,0,2,1]),
  (false,[1,0,2,1,3,2,4,3,5,4,6,5]),
  (false,[1,0,2,1,3,2,4,3]),
  (false,[1,0,2,1,3,2,4,3,5,4]),
  (false,[1,0,2,1]),
  (false,[1,0,2,1,3,2]),
  (false,[1,0,2,1,3,2,4,3]),
  (false,[1,0]),
  (false,[1,0,2,1]),
  (false,[5,3,2,1,0,5,4,3,2,1,7,6,5,4,3,2,7,6,5,4,3,8,7,6,5,4]),
  (false,[4,3,2,1,0,6,5,4,3,2,1,6,5,4,3,2]),
  (false,[5,4,3,2,1,0]),
  (false,[3,2,1,4,3,5,6,4,2,0,2,4,3,6,5,4]),
  (false,[2,1,0,4,3,2,1,4,3,2,5,4,3,6,5,4]),
  (false,[3,2,1,0,3,2,1,4,3,2]),
  (false,[4,2,1,0,4,3,2,1,6,5,4,3,2,6,5,4,3,7,6,5,4]),
  (false,[3,2,1,0,5,4,3,2,1,5,4,3,2]),
  (false,[3,2,1,0,5,4,3,2,1,5,4,3,2,6,5,4,3]),
  (false,[4,3,2,1,0]),
  (false,[4,3,2,1,0,4,3,2,1]),
  (false,[5,3,2,1,0,5,4,3,2,1,7,6,5,4,3,2,7,6,5,4,3]),
  (false,[4,3,2,1,0,6,5,4,3,2,1]),
  (false,[4,3,2,1,0,6,5,4,3,2,1,6,5,4,3,2]),
  (false,[5]),
  (false,[5,4,3,2,1,0]),
  (false,[1,0,2,3,1,3,5,4]),
  (false,[1,2,0,2]),
  (false,[1,2,0,2,4,3]),
  (false,[1,0,1,2,3,4]),
  (false,[1,0,2,1]),
  (false,[2,1,3,4,2,0,2,4,3]),
  (false,[1,0,3,2,1,3,2,4,3,5,4]),
  (false,[2,1,0,2,1,3,2]),
  (false,[2,1,0,2,1,3,2,4,3]),
  (false,[3,2,1,4,3,5,6,4,2,0,2,4,3,6,5,4]),
  (false,[2,1,0,4,3,2,1,4,3,2,5,4,3]),
  (false,[3,2,1,0,3,2,1]),
  (false,[3,2,1,0,3,2,1,4,3,2]),
  (false,[0,1,3]),
  (false,[0]),
  (false,[0]),
  (false,[0,1]),
  (false,[1,0,2,3,1,3]),
  (false,[1,0,2,3,1,3,5,4]),
  (false,[1,2,0,2]),
  (false,[1,0,1,2,3]),
  (false,[1,0]),
  (false,[1,0,2,1]),
  (false,[4,3,2,0,5,4,2,1,6,4,3,2,6,5,4,3]),
  (false,[4,3,1,0,5,3,2,1]),
  (false,[2,0,2,1]),
  (false,[3,2,0,4,2,1]),
  (false,[3,2,0,4,2,1,4,3,2]),
  (false,[3,1,0]),
  (false,[3,1,0,3,2,1]),
  (false,[0]),
  (false,[2,0,2,1])]

def accepts : List Cell → List (Bool × Names) → Bool
  | [],[] => true
  | c::l,d::v => matchesCell c d && accepts l v
  | _,_ => false

theorem all (rows : List Cell) (d : List (Bool × Names)) (h : accepts rows d=true) :
    ∀ c ∈ rows, law equip c := by
  induction rows generalizing d with
  | nil => simp
  | cons c l ih =>
    cases d with
    | nil => contradiction
    | cons b d =>
      rw [accepts,Bool.and_eq_true] at h
      intro t he
      rcases List.mem_cons.mp he with rfl|e
      · exact proofCell h.1
      · exact ih d h.2 t e

set_option maxHeartbeats 1500000 in
theorem certified : accepts cells13 tapes=true := by decide +kernel

theorem valid : Model book13 equip where
  zero := rfl
  outside := by
    intro i h
    unfold equip circuit
    rw [ite_eq_right (show i∉keys13 from h)];rfl
  equations := all _ _ certified

def operation (j : Int) :=
  if j<0 then back (circuit j.natAbs) else circuit j.natAbs

def compiled : W → Pack
  | [] => (false,[])
  | i::l => plus (operation i) (compiled l)

theorem compile_ok (w : W) : read equip w=meaning (compiled w) := by
  induction w with
  | nil => rfl
  | cons i l ih =>
    have hh : letter equip i=meaning (operation i) := by
      by_cases e : i=0
      · subst i;rfl
      · unfold letter operation
        rw [ite_eq_right e]
        split
        · exact (back_ok _).symm
        · rfl
    rw [Words.read,compiled,sum_ok,hh,ih]

theorem first : read equip [8,-3,8,-3]=1 := by
  rw [compile_ok,sound _ [2,1,0,3,2,1,0]]
  rw [show run (compiled [8,-3,8,-3]) [2,1,0,3,2,1,0]=(false,[]) by decide +kernel];rfl
theorem last : read equip [23,-18,23,-18]=1 := by
  rw [compile_ok,sound _ [2,1,0,3,2,1,0]]
  rw [show run (compiled [23,-18,23,-18]) [2,1,0,3,2,1,0]=(false,[]) by decide +kernel];rfl
theorem distinguishing : read equip [21,-25,26,-21,-26,25]=minus := by
  rw [compile_ok,sound _ [1,0,1,0,0]]
  rw [show run (compiled [21,-25,26,-21,-26,25]) [1,0,1,0,0]=(true,[]) by decide +kernel]
  exact right _

#print axioms valid
#print axioms distinguishing
end FourByFour.Shadow
end FileShadow

/- Original file Complete.lean -/
section FileComplete
/- Comparing the two specific elements does not presuppose a sign
   on the abelianization. The signed permutation lift detects the
   difference already in the unlabelled group modulo the corner.
   Only afterwards do we construct the extra coordinate. -/
namespace FourByFour.Book.More
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Full
open FourByFour.Strip.Normal FourByFour.Shadow FourByFour.Assembly

def image := book13.eval valid
theorem evalRead (w : W) : image.f (read book13.sym w)=read equip w := by
  induction w with
  | nil => exact image.unit
  | cons i w ih =>
    rw [Words.read,Words.read,image.prod,ih]
    have hh := book13.symbol valid i.natAbs
    change image.f _=_ at hh
    unfold letter
    split
    · rw [image.unit]
    · split
      · rw [image.inv,hh]
      · rw [hh]

theorem passesTop : image.f board.exchange=1 := by
  rw [← board.top_exchange]
  change image.f (read book13.sym [8,-3,8,-3])=1
  rw [evalRead,Shadow.first]

theorem passesBottom : image.f board.other=1 := by
  change image.f (read book13.sym [23,-18,23,-18])=1
  rw [evalRead,Shadow.last]

theorem marked : image.f board.mark=Turn.minus := by
  have eq : board.mark = read book13.sym [21,-25,26,-21,-26,25] := by
    change read book13.sym [21]*read book13.sym [-25,26]*(read book13.sym [21])⁻¹*
      (read book13.sym [-25,26])⁻¹=_
    rw [← read_bar,← read_bar,← read_app,← read_app,← read_app]; rfl
  rw [eq,evalRead,distinguishing]

theorem inside {g : book13.Group} (h : Normal board.exchange g) : image.f g=1 := by
  induction h with
  | one => exact image.unit
  | gen g => rw [conjug,image.prod,image.prod,image.inv,passesTop,right,linv]
  | mul _ _ i j => rw [image.prod,i,j,left]
  | inv _ i => rw [image.inv,i,inv_unique (left 1)]

theorem survives : π board.exchange board.mark ≠ 1 := by
  intro h
  exact Turn.nontrivial (marked.symm.trans (inside (Normal.get h)))

theorem different : read (π board.exchange ∘ bottom board.t) Nine.X ≠ π board.exchange board.mark := by
  rw [read_q]
  intro e
  have eq : π board.exchange (board.other⁻¹*board.mark) = 1 := by
    change (π board.exchange board.other)⁻¹*π board.exchange board.mark=1
    change π board.exchange board.other=_ at e
    rw [e,linv]
  have h := inside (Normal.get eq)
  rw [image.prod,image.inv,passesBottom,marked,inv_unique (left 1),left] at h
  exact Turn.nontrivial h

theorem two {g : book13.Group} (h : Pure board.p g) :
    π board.exchange g=1 ∨ π board.exchange g=π board.exchange board.mark :=
  ((board.basicBands different survives).exactly_two (x:=π board.chart.loop g)).mp h

theorem twice : Invol (π board.exchange board.mark) :=
  (board.basicBands different survives).upper.invz

structure Bit where
  bit : Bool

instance : Grp Bit where
  one := ⟨false⟩
  mul a b := ⟨a.bit ^^ b.bit⟩
  inv := id
  assoc a b c := congrArg Bit.mk (Bool.xor_assoc a.bit b.bit c.bit)
  left a := congrArg Bit.mk (Bool.false_xor a.bit)
  right a := congrArg Bit.mk (Bool.xor_false a.bit)
  linv a := congrArg Bit.mk (Bool.xor_self a.bit)
  rinv a := congrArg Bit.mk (Bool.xor_self a.bit)

noncomputable def digit (g : book13.Group) : Bit := by
  classical
  exact ⟨if π board.exchange g=1 then false else true⟩

noncomputable def seeBit : Observer (coordinates t13) Bit where
  ab x y := congrArg Bit.mk (Bool.xor_comm x.bit y.bit)
  see := digit
  join := by
    intro g h a b
    have q : π board.exchange (g*h)=π board.exchange g*π board.exchange h := rfl
    have e : π board.exchange board.mark*π board.exchange board.mark=1 := twice
    unfold digit
    rcases two a with w|w <;> rcases two b with v|v <;>
      rw [q,w,v]
    · rw [left,ite_eq_left (Eq.refl (1 : Q board.exchange))];rfl
    · rw [left,ite_eq_right survives,ite_eq_left (Eq.refl (1 : Q board.exchange))];rfl
    · rw [right,ite_eq_right survives,ite_eq_left (Eq.refl (1 : Q board.exchange))];rfl
    · rw [e,ite_eq_right survives,ite_eq_left (Eq.refl (1 : Q board.exchange))];rfl

noncomputable def sign : Sign Lattice where
  bit x := ((Ab.descend _ seeBit).f x).bit
  mul x y := by rw [Hom.prod];rfl

theorem test (g : book13.Group) (h : Pure board.p g) :
    sign.bit (Ab.take _ g)=(digit g).bit := by
  unfold sign
  dsimp only
  rw [Ab.computes (coordinates t13) seeBit g h];rfl

theorem positive {g : book13.Group} (p : Pure board.p g) (e : π board.exchange g=1) :
    sign.bit (Ab.take _ g)=false := by rw [test _ p];unfold digit;rw [ite_eq_left e]

theorem bottom_ok : sign.bit (Ab.take _ board.other)=false := by
  apply positive board.pother
  rcases two board.pother with h|h
  · exact h
  · exact False.elim (different ((read_q board.exchange (bottom board.t) Nine.X).trans h))

theorem odd : sign.bit (Ab.take _ board.mark)=true := by
  rw [test _ board.pmark]
  unfold digit;rw [ite_eq_right survives]

theorem allCorners (g : book13.Group) :
    sign.bit (Ab.take _ (conjug g board.exchange))=false := by
  apply positive (board.chart.pure_loop.shift g)
  change (π board.exchange g)⁻¹*π board.exchange board.exchange*π board.exchange g=1
  rw [kill,right,linv]

noncomputable def readings : Result.Reading board.chart Lattice :=
  ⟨Ab.take _,wind,Ab.comm _,Ab.onto _,Ab.combine _,
    by intros;unfold wind;rw [observe_prod,Int.neg_add],calibrated,sign,allCorners⟩

/-- All 78 integer slots and the extra bit, with no hypotheses. -/
theorem thirteen (w : Result.Pair → Int) (b : Bool) :
    ∃ x, (wind x=w ∧ sign.bit x=b) ∧ ∀ y, wind y=w → sign.bit y=b → y=x :=
  realization.thirteen readings bottom_ok odd w b

#print axioms thirteen
end FourByFour.Book.More
end FileComplete

/- Original file OrderTwo.lean -/
section FileOrderTwo
/- The displayed sixteen-slide loop in the concrete computation. -/
namespace FourByFour.Book.More
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words FourByFour.Full
open FourByFour.Strip.Normal FourByFour.Assembly

def initial := start.foldl (fun x i => x+2^i) (0:Nat)
def next (m : Nat) (a : Move) := m ^^^ 2^a.1 ^^^ 2^a.2
def translate (m : Nat) : List Move → W
  | [] => []
  | a::w =>
    let m' := next m a
    let i : Int := if a.1+4=a.2 then id13 m a.1
      else if a.2+4=a.1 then -(id13 m' a.2:Int) else 0
    if i=0 then translate m' w else i :: translate m' w

def signal : W := [8,-3,-22,21,3,-8,-21,22]
theorem reads : initial=65423 ∧ translate initial path=signal := by decide +kernel
def exampleLoop := read book13.sym signal
theorem shadowValue : image.f exampleLoop=Shadow.Turn.minus := by
  rw [exampleLoop,evalRead,Shadow.compile_ok,Shadow.sound _ [2,1,0,0,2,1,3,2,1,1,0]]
  rw [show Shadow.run (Shadow.compiled signal) [2,1,0,0,2,1,3,2,1,1,0]=(true,[]) by decide +kernel]
  exact right _

def tr := lens book13 shape13
theorem one_tr (w : W) : t13.f (read book13.sym w)=read tr w := by
  induction w with
  | nil => exact t13.unit
  | cons i w ih =>
    rw [Words.read,Words.read,t13.prod,ih]
    have hh : t13.f (book13.sym i.natAbs) = tr i.natAbs := book13.symbol record13 _
    unfold letter
    split
    · rw [t13.unit]
    · split
      · rw [t13.inv,hh]
      · rw [hh]

theorem small_all (w : W) (h : runs keys13 w) : Trace.Small (read tr w) 13 := by
  induction w with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons i w ih =>
    rw [Words.read]
    apply Trace.Small.mul _ (ih (fun x h' => h _ (List.mem_cons_of_mem _ h')))
    have ht := h i (List.mem_cons_self ..)
    have he : Trace.Small (tr i.natAbs) 13 := by
      have r : keys13.all (fun k => decide ((shape13 k).2.2≤13))=true := by decide +kernel
      unfold tr lens;rw [ite_eq_left (show i.natAbs∈book13.keys from ht)]
      exact Trace.local_hop _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp r _ ht))
    unfold letter
    split
    · exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
    · split
      · exact small_back he
      · exact he

theorem traces : t13.f exampleLoop=1 := by
  rw [exampleLoop,one_tr]
  apply Trace.same_sound 13
  · exact small_all _ (by unfold runs;decide +kernel)
  · exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  · decide +kernel

theorem closed : Pure (coordinates t13) exampleLoop := by
  intro i
  change (t13.f exampleLoop).step i=i
  rw [traces];rfl

noncomputable def torsion := Ab.take (coordinates t13) (read book13.sym (translate initial path))
theorem displays : torsion=Ab.take (coordinates t13) exampleLoop := by
  unfold torsion;rw [reads.2];rfl

theorem oddExample : sign.bit torsion=true := by
  rw [displays,test _ closed]
  have h : π board.exchange exampleLoop≠1 := fun q =>
    Shadow.Turn.nontrivial (shadowValue.symm.trans (inside (Normal.get q)))
  unfold digit;rw [ite_eq_right h]

theorem invariantExample (p : Result.Pair) : wind torsion p=0 := by
  rw [displays,wind,Book.value _ closed,traces]
  rfl

theorem hasOrderTwo : torsion≠1 ∧ torsion*torsion=1 := by
  constructor
  · intro h;have z := oddExample;rw [h,sign.unit] at z; contradiction
  · obtain ⟨x,_,u⟩ := thirteen (fun _ => 0) false
    have eq : (1:Lattice)=x := by
      apply u
      · funext i
        have a : wind (1*1) i=wind 1 i+wind 1 i := readings.add 1 1 i
        rw [left] at a;omega
      · exact sign.unit
    refine Eq.trans (u _ ?_ ?_) eq.symm
    · funext i
      have a : wind (torsion*torsion) i=wind torsion i+wind torsion i :=
        readings.add _ _ i
      rw [a,invariantExample];rfl
    · rw [sign.mul,oddExample];rfl

theorem entireKernel (x : Lattice) : (∀ p, wind x p=0) ↔ x=1 ∨ x=torsion := by
  have u : ∀ p, wind 1 p=0 := by
    intro i; have a : wind (1*1) i=wind 1 i+wind 1 i := readings.add 1 1 i
    rw [left] at a;omega
  constructor
  · intro h
    obtain ⟨y,_,e⟩ := thirteen (fun _ => 0) (sign.bit x)
    have eq := e x (funext h) rfl
    cases a : sign.bit x
    · exact .inl (eq.trans (e _ (funext u) (sign.unit.trans a.symm)).symm)
    · exact .inr (eq.trans (e _ (funext invariantExample) (oddExample.trans a.symm)).symm)
  · rintro (rfl|rfl)
    · exact u
    · exact invariantExample

theorem certificate : path.length=16 ∧ Spin.Closed path ∧
    (∀ i ∈ start, ∀ j ∈ start, i<j → turns i j path=0) ∧
    ¬ Spin.H path [] ∧ torsion≠1 ∧ torsion*torsion=1 ∧ sign.bit torsion=true ∧
    (∀ x, (∀ p, wind x p=0) ↔ x=1 ∨ x=torsion) :=
  ⟨Spin.obstruction.1,legal_closed,Spin.obstruction.2.2.1,Spin.obstruction.2.2.2,
    hasOrderTwo.1,hasOrderTwo.2,oddExample,entireKernel⟩

#print axioms certificate
end FourByFour.Book.More
end FileOrderTwo

/- Original file Relabel.lean -/
section FileRelabel
/- Equivariance of the discrete coordinates. The apparent ordering of
   the crossing record disappears for pure elements. -/
namespace FourByFour.Book
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
namespace Trace

def earlier (i j : Nat) : Int := if i<j then 1 else 0
def Oriented (t : Trace) := ∀ i j, t.charge i j - t.charge j i =
  earlier i j - earlier (t.step i) (t.step j)

theorem Oriented.unit : Oriented 1 := by
  intro i j;change (0:Int)-0=earlier i j-earlier i j;omega
theorem Oriented.mul {x y : Trace} (u : Oriented x) (v : Oriented y) : Oriented (x*y) := by
  intro i j
  rw [weight_prod,weight_prod,step_prod,step_prod]
  have a := u i j; have b := v (x.step i) (x.step j);omega
theorem Oriented.inv {x : Trace} (u : Oriented x) : Oriented x⁻¹ := by
  intro i j
  rw [weight_inv,weight_inv,step_inv,step_inv]
  have h := u (x.back i) (x.back j)
  rw [x.after,x.after] at h;omega

theorem swap_cost (p q i j : Nat) (h : p≤q) :
    earlier i j-earlier (rankMove p q i) (rankMove p q j)=
      (if i=p ∧ p<j ∧ j≤q then 1 else 0) - (if j=p ∧ p<i ∧ i≤q then 1 else 0) := by
  unfold rankMove earlier
  repeat' first | omega | split

theorem orientedJump (g p q : Nat) : Oriented (hop g p q) := by
  rw [hop];split
  · rename_i h
    intro i j
    dsimp only
    rw [swap_cost _ _ _ _ h]
    unfold cross
    split
    · repeat' first | omega | split
    · rfl
  · exact Oriented.unit

theorem acts (s : Catalogue) (J : Nat → Jump) (h : Model s (lens s J))
    (x : s.Group) : Oriented ((s.eval h).f x) := by
  obtain ⟨w,hw,rfl⟩ := s.reaches x
  clear hw
  induction w with
  | nil => rw [Words.read,Hom.unit];exact Oriented.unit
  | cons i w ih =>
    rw [Words.read,Hom.prod]
    refine Oriented.mul ?_ ih
    have hs : Oriented ((s.eval h).f (s.sym i.natAbs)) := by
      rw [s.symbol]
      unfold lens
      split
      · exact orientedJump _ _ _ 
      · exact Oriented.unit
    unfold letter
    split
    · rw [Hom.unit];exact Oriented.unit
    · split
      · rw [Hom.inv];exact hs.inv
      · exact hs

end Trace

theorem twoOrders (s : Catalogue) (J : Nat → Jump) (h : Model s (lens s J))
    {x : s.Group} (a : Pure (coordinates (s.eval h)) x) (i j : Nat) :
    ((s.eval h).f x).charge i j = ((s.eval h).f x).charge j i := by
  have e : ∀ i, ((s.eval h).f x).step i=i := a
  have u := Trace.acts s J h x i j
  rw [e,e] at u;omega

theorem rotate {G : Type} [Grp G] (f : Hom G Trace) (g x : G)
    (a : Pure (coordinates f) x) (i j : Nat) :
    observe f (Ab.take _ (conjug g x)) ((f.f g).step i) ((f.f g).step j) =
    observe f (Ab.take _ x) i j := by
  rw [value _ (a.shift g),value _ a,transported _ _ _ a,Trace.before,Trace.before]

namespace More
open Normal
theorem signInvariant (g x : book13.Group) (a : Pure board.p x) :
    sign.bit (Ab.take _ (conjug g x))=sign.bit (Ab.take _ x) := by
  rw [test _ (a.shift g),test _ a]
  have e : π board.exchange (conjug g x)=1 ↔ π board.exchange x=1 := by
    change (π board.exchange g)⁻¹ * π board.exchange x * π board.exchange g=1 ↔ _
    constructor
    · intro h
      have r := congrArg (fun z => π board.exchange g * z * (π board.exchange g)⁻¹) h
      rw [← assoc,← assoc,rinv,left,assoc,rinv,right,right,rinv] at r;exact r
    · intro h;rw [h,right,linv]
  unfold digit
  by_cases k : π board.exchange x=1
  · rw [ite_eq_left k,ite_eq_left (e.mpr k)]
  · rw [ite_eq_right k,ite_eq_right (mt e.mp k)]
end More

#print axioms twoOrders
#print axioms More.signInvariant
end FourByFour.Book
end FileRelabel

/- Original file LocalColumn.lean -/
section FileLocalColumn
/- Winding columns realised individually on the 4 by 4 board. -/
namespace FourByFour
open Spin

def spinPair := first ++ first
def column (i j a b : Nat) : Int := if a=i ∧ b=j then 1 else 0

/-- A positive unit motion on sites zero and one. The same crossing is seen
if the relative vector between those sites is reversed. -/
theorem local_column :
    start.all (fun a => start.all fun b =>
      decide (a=b ∨ turns a b spinPair =
        if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then (1 : Int) else 0)) = true := by
  decide +kernel

theorem local_value {a b : Nat} (ha : a ∈ start) (hb : b ∈ start) (h : a ≠ b) :
    turns a b spinPair =
      if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then (1 : Int) else 0 :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp local_column a ha) b hb)).resolve_left h

theorem local_fixed {a : Nat} (ha : a ∈ start) : trace a spinPair = a :=
  closed_trace (by decide +kernel : play start spinPair = some start) ha

def ready (i j : Nat) (w : List Move) : Bool :=
  match play start w with
  | some t => t.all (fun k => start.contains k) && (play t spinPair == some t) &&
              (trace i w == 0) && (trace j w == 1)
  | none => false

theorem transported {i j : Nat} {w : List Move} (hi : i ∈ start) (hj : j ∈ start)
    (hij : i < j) (hw : ready i j w = true) :
    Closed (w++spinPair++undo w) ∧
    ∀ a ∈ start, ∀ b ∈ start, a < b → turns a b (w++spinPair++undo w) = column i j a b := by
  unfold ready at hw
  split at hw
  · rename_i t ht
    simp only [Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨⟨⟨hs,hp⟩,h0⟩,h1⟩ := hw
    constructor
    · unfold Closed
      rw [List.append_assoc,play_append ht,play_append hp]
      exact undo_play ht
    intro a ha b hb hab
    have hpos (k : Nat) (hk : k ∈ start) : trace k w ∈ start :=
      List.contains_iff_mem.mp (List.all_eq_true.mp hs _ (trace_mem ht hk))
    have hne : trace a w ≠ trace b w :=
      fun eq => Nat.ne_of_lt hab (trace_inj ht ha hb eq)
    have hA := hpos a ha
    have hB := hpos b hb
    rw [turns_app,turns_app, trace_app, trace_app,local_fixed hA,local_fixed hB,turns_back ht ha hb,
      local_value hA hB hne, column]
    have hzero (k : Nat) (hk : k ∈ start) : trace k w = 0 ↔ k = i :=
      ⟨fun e => trace_inj ht hk hi (e.trans h0.symm),fun e => e.symm ▸ h0⟩
    have hone (k : Nat) (hk : k ∈ start) : trace k w = 1 ↔ k = j :=
      ⟨fun e => trace_inj ht hk hj (e.trans h1.symm),fun e => e.symm ▸ h1⟩
    simp only [hzero a ha, hzero b hb, hone a ha, hone b hb]
    repeat' first | split | omega
  · contradiction

end FourByFour
end FileLocalColumn

/- Original file Basis.lean -/
section FileBasis
/- Two circuits replacing the table of seventy-eight approaches.
   The first shifts one hole along a fourteen-cycle. The second
   appends the corner exchange, fixing 0 and cycling the rest. -/
namespace FourByFour
open Spin

namespace Circuit
def tour : List Move :=
  [(8,4),(12,8),(13,12),(9,13),(10,9),(14,10),(15,14),
   (11,15),(7,11),(3,7),(2,3),(1,2),(0,1),(4,0)]
def fixing := tour ++ first
def trail := [8,12,13,9,10,14,15,11,7,3,2]

def Same (s t : Board) := ∀ i, i∈s ↔ i∈t
def Travel (u : List Move) := ∃ t, play start u = some t ∧ Same start t
def certify (w : List Move) : Bool :=
  match play start w with
  | some t => (start.all fun x => t.contains x) && (t.all fun x => start.contains x)
  | none => false

theorem certify_ok {w : List Move} (h : certify w=true) : Travel w := by
  unfold certify at h
  split at h
  · rename_i t e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨t,e,fun i =>
      ⟨fun f => List.contains_iff_mem.mp (List.all_eq_true.mp a i f),
       fun f => List.contains_iff_mem.mp (List.all_eq_true.mp b i f)⟩⟩
  · contradiction

variable {s t r : Board} {w u : List Move}
theorem replay (leg : play s w=some r) (e : Same s t) :
    ∃ b, play t w=some b ∧ Same r b := by
  induction w generalizing s t with
  | nil =>
    have h : s=r := Option.some.inj leg
    subst r;exact ⟨_,rfl,e⟩
  | cons m w ih =>
    obtain ⟨a,b,c,d⟩ := play_cons leg
    have fe : Same (s.map (jump m)) (t.map (jump m)) := by
      intro x;unfold Same at e;simp only [List.mem_map,e]
    obtain ⟨q,f,z⟩ := ih d fe
    refine ⟨q,?_,z⟩
    rw [play,ite_eq_left];exact f
    simp [a,(e _).mp b,show m.2∉t from fun k => c ((e _).mpr k)]

theorem Travel.join (f : Travel w) (g : Travel u) : Travel (w++u) := by
  obtain ⟨a,e,h⟩ := f
  obtain ⟨b,v,k⟩ := g
  obtain ⟨d,r,j⟩ := replay v h
  exact ⟨d,(play_append e u).trans r,fun i => (k i).trans (j i)⟩

def pushes (w : List Move) : Nat → List Nat → Bool
  | _, [] => true
  | b, a::l => (trace a w == b) && pushes w a l

theorem bring (valid : Travel w) (lock : Prop) (fixed : lock → trace 0 w=0)
    {a b : Nat} {l : List Nat} (h : pushes w b l=true) (e : a∈b::l) :
    ∃ p, Travel p ∧ trace a p=b ∧ (lock → trace 0 p=0) := by
  induction l generalizing b with
  | nil =>
    have u : a=b := by simpa using e
    exact ⟨[],⟨start,rfl,fun _ => Iff.rfl⟩,u,fun _ => rfl⟩
  | cons k l ih =>
    rcases List.mem_cons.mp e with eq|e
    · exact ⟨[],⟨start,rfl,fun _ => Iff.rfl⟩,eq,fun _ => rfl⟩
    rw [pushes,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨p,hp,j,v⟩ := ih h.2 e
    exact ⟨p++w,hp.join valid,by rw [trace_app,j,h.1],
      fun g => by rw [trace_app,v g,fixed g]⟩

theorem both : certify tour=true ∧ certify fixing=true ∧ trace 0 fixing=0 ∧
    pushes tour 0 (trail++[1])=true ∧ pushes fixing 1 trail=true ∧
    start.all (fun i => (0::(trail++[1])).contains i)=true ∧
    start.all (fun i => i==0 || (1::trail).contains i)=true := by decide +kernel

theorem circuit {i j : Nat} (hi : i∈start) (hj : j∈start) (ne : i≠j) :
    ∃ p, Travel p ∧ trace i p=0 ∧ trace j p=1 := by
  obtain ⟨a,b,c,d,g,t,v⟩ := both
  obtain ⟨p,hp,r,_⟩ := bring (certify_ok a) False False.elim d
    (a:=i) (List.contains_iff_mem.mp (List.all_eq_true.mp t i hi))
  obtain ⟨s,leg,h⟩ := hp
  have m := (h _).mpr (trace_mem leg hj)
  have k := Bool.or_eq_true_iff.mp (List.all_eq_true.mp v _ m)
  have x := k.resolve_left (fun y => ne (trace_inj leg hi hj (r.trans (eq_of_beq y).symm)))
  obtain ⟨q,hq,f,z⟩ := bring (certify_ok b) True (fun _ => c) g
    (a:=trace j p) (List.contains_iff_mem.mp x)
  exact ⟨p++q,Travel.join ⟨s,leg,h⟩ hq,by rw [trace_app,r,z trivial],by rw [trace_app,f]⟩

theorem all_ready {i j : Nat} (hi : i∈start) (hj : j∈start) (ne : i≠j) :
    ∃ w, ready i j w=true := by
  obtain ⟨w,⟨t,e,h⟩,p,q⟩ := circuit hi hj ne
  have ok : play t spinPair=some t := by
    obtain ⟨a,b,_⟩ := replay (by decide +kernel : play start spinPair=some start) h
    have c : a=t := by
      rw [← play_map b]
      exact (List.map_congr_left (g:=id) (fun _ m =>
        local_fixed ((h _).mpr m))).trans (List.map_id _)
    exact b.trans (congrArg some c)
  have g : t.all (fun i => start.contains i)=true :=
    List.all_eq_true.mpr fun i x => List.contains_iff_mem.mpr ((h i).mpr x)
  exact ⟨w,by simp only [ready,e,g,p,q,ok,beq_self_eq_true,Bool.and_self]⟩
end Circuit

theorem basis {i j : Nat} (hi : i ∈ start) (hj : j ∈ start) (hij : i<j) :
    ∃ w, Closed w ∧ ∀ a ∈ start, ∀ b ∈ start, a < b → turns a b w = column i j a b := by
  obtain ⟨w,h⟩ := Circuit.all_ready hi hj (Nat.ne_of_lt hij)
  exact ⟨_,transported hi hj hij h⟩

#print axioms Circuit.both
#print axioms Circuit.all_ready
#print axioms basis
end FourByFour
end FileBasis

/- Original file Thirteen.lean -/
section FileThirteen
/- Realise arbitrary integral data, not just the 78 standard vectors. -/
namespace FourByFour
open Spin

theorem turns_add {u : List Move} (hu : Closed u) (v : List Move) {x y : Nat}
    (hx : x ∈ start) (hy : y ∈ start) :
    turns x y (u++v) = turns x y u + turns x y v := by
  rw [turns_app, closed_trace hu hx, closed_trace hu hy]
theorem turns_sub {u : List Move} (hu : Closed u) {x y : Nat} (hx : x ∈ start) (hy : y ∈ start) :
    turns x y (undo u) = -turns x y u := by
  have h := turns_back hu hx hy
  rw [closed_trace hu hx, closed_trace hu hy] at h
  exact h

def repeatWord (w : List Move) : Nat → List Move
  | 0 => []
  | k+1 => repeatWord w k ++ w

theorem repeated {w : List Move} (h : Closed w) (k : Nat) :
    Closed (repeatWord w k) ∧ ∀ i ∈ start, ∀ j ∈ start,
      turns i j (repeatWord w k) = ↑k * turns i j w := by
  induction k with
  | zero => exact ⟨rfl,fun i _ j _ => by simp [repeatWord, turns]⟩
  | succ k ih =>
    refine ⟨ih.1.append h,?_⟩
    intro i hi j hj
    rw [repeatWord,turns_add ih.1 w hi hj,ih.2 i hi j hj]
    simp [Int.add_mul]

theorem scale {w : List Move} (h : Closed w) (k : Int) :
    ∃ v, Closed v ∧ ∀ i ∈ start, ∀ j ∈ start, turns i j v = k * turns i j w := by
  cases k with
  | ofNat m => exact ⟨_,repeated h m⟩
  | negSucc m =>
    obtain ⟨hw,hv⟩ := repeated h (m+1)
    refine ⟨_, undo_play hw,?_⟩
    intro i hi j hj
    rw [turns_sub hw hi hj,hv i hi j hj]
    rw [show Int.negSucc m = -((m+1:Nat):Int) by omega,Int.neg_mul]

theorem pair_valid {p : Nat × Nat} {s : Board} (hs : s.Pairwise (· < ·))
    (h : p ∈ pairs s) : p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 := by
  induction s with
  | nil => simp [pairs] at h
  | cons a t ih =>
    obtain ⟨g,r⟩ := List.pairwise_cons.mp hs
    rw [pairs,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ hb,g b hb⟩
    · obtain ⟨g₁,g₂,g₃⟩ := ih r h
      exact ⟨List.mem_cons_of_mem _ g₁,List.mem_cons_of_mem _ g₂,g₃⟩

def Realizes (f : Nat → Nat → Int) (w : List Move) : Prop :=
  Closed w ∧ ∀ a ∈ start, ∀ b ∈ start, a < b → turns a b w = f a b

theorem fill (l : List (Nat × Nat)) (hm : ∀ p ∈ l, p ∈ pairs start)
    (f : Nat → Nat → Int)
    (hz : ∀ i ∈ start, ∀ j ∈ start, i<j → (i,j) ∉ l → f i j = 0) : ∃ w, Realizes f w := by
  induction l generalizing f with
  | nil =>
    exact ⟨[],rfl,fun i hi j hj h => (hz i hi j hj h (by simp)).symm⟩
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,hj,hl⟩ := pair_valid (by decide +kernel : start.Pairwise (· < ·))
      (hm (i,j) (List.mem_cons_self ..))
    obtain ⟨u,hu,hb⟩ := basis hi hj hl
    obtain ⟨v,hv,hs⟩ := scale hu (f i j)
    let g := fun a b => f a b - f i j * column i j a b
    have rest : ∀ a ∈ start, ∀ b ∈ start, a<b → (a,b) ∉ l → g a b = 0 := by
      intro a ha b hb' hlt hn
      by_cases h : a=i ∧ b=j
      · rcases h with ⟨rfl,rfl⟩
        simp [g,column]
      · have hg : (a,b) ∉ (i,j)::l := by simp [h,hn]
        simp [g, column,h,hz a ha b hb' hlt hg]
    obtain ⟨t,ht,hr⟩ := ih (fun z hz' => hm z (List.mem_cons_of_mem _ hz')) g rest
    refine ⟨t++v,ht.append hv,?_⟩
    intro a ha b hb' hlt
    rw [turns_add ht v ha hb',hr a ha b hb' hlt,hs a ha b hb',hb a ha b hb' hlt]
    exact Int.sub_add_cancel _ _

theorem onto (f : Nat → Nat → Int) : ∃ w, Realizes f w :=
  fill (pairs start) (fun _ h => h) f fun _ hi _ hj h hn => False.elim
    (hn (includesPair (by decide +kernel : start.Pairwise (· < ·)) hi hj h))

/-- Every prescribed winding vector occurs in at least two different classes. -/
theorem two_classes (f : Nat → Nat → Int) :
    ∃ u v, Realizes f u ∧ Realizes f v ∧ ¬H u v := by
  obtain ⟨u,h,hu⟩ := onto f
  have hp : Closed path := legal_closed
  refine ⟨u,path++u,⟨h,hu⟩,⟨hp.append h,?_⟩,?_⟩
  · intro a ha b hb hlt
    rw [turns_add hp u ha hb,winding_zero ha hb hlt,hu a ha b hb hlt,Int.zero_add]
  · intro he
    let y : V := fun _ => Tri.p
    have hh := invariant he y
    rw [cube_app hp h] at hh
    unfold cube at hh
    have hu' := (play_legal h).proper
    have ht : y = cube path y := cancel_spin hu' (cancel_spin hu' (cancel_spin hu' hh))
    have hb := detect y
    rw [← ht] at hb
    exact (by decide : Tri.p ≠ -Tri.p) hb

#print axioms two_classes
end FourByFour
end FileThirteen
