import StripCore
noncomputable section

/- Original file Closure.lean -/
section FileClosure
/- A small, self-contained quotient by the normal closure of one element. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

def conjug (x t : G) := x⁻¹*t*x

@[simp] theorem conjug_one (x : G) : conjug x 1 = 1 := by rw [conjug,right,linv]
theorem conjug_mul (x a b : G) : conjug x (a*b) = conjug x a * conjug x b := by
  unfold conjug
  simp only [assoc]
  rw [← assoc x,rinv,left]
theorem conjug_inv (x a : G) : conjug x a⁻¹ = (conjug x a)⁻¹ := by
  unfold conjug; rw [rev,rev,dual,assoc]
theorem conjug_conjug (x y a : G) : conjug y (conjug x a) = conjug (x*y) a := by
  unfold conjug; rw [rev]; simp only [assoc]

inductive Normal (t : G) : G → Prop
  | one : Normal t 1
  | gen (x : G) : Normal t (conjug x t)
  | mul {a b : G} : Normal t a → Normal t b → Normal t (a*b)
  | inv {a : G} : Normal t a → Normal t a⁻¹

namespace Normal
variable {t u v x y : G}

theorem self (t : G) : Normal t t := by
  have h := gen (t:=t) 1
  rw [conjug,inv_unique (left 1),left,right] at h
  exact h

theorem transport (h : Normal t x) (a : G) : Normal t (conjug a x) := by
  induction h with
  | one => rw [conjug_one]; exact one
  | gen y => rw [conjug_conjug]; exact gen _
  | mul _ _ ih jh => rw [conjug_mul]; exact ih.mul jh
  | inv _ ih => rw [conjug_inv]; exact ih.inv

def rel (t u v : G) := Normal t (u⁻¹*v)

theorem refl (t x : G) : rel t x x := by unfold rel; rw [linv]; exact one
theorem sym {u v : G} (h : rel t u v) : rel t v u := by
  unfold rel at *
  have he := h.inv
  rw [rev,dual] at he
  exact he
theorem trans (h : rel t u v) (k : rel t v x) : rel t u x := by
  unfold rel at *
  have he := h.mul k
  rw [assoc,← assoc v,rinv,left] at he
  exact he
theorem times (h : rel t u v) (k : rel t x y) : rel t (u*x) (v*y) := by
  apply trans (v:=v*x)
  · unfold rel at *
    rw [rev,assoc,← assoc u⁻¹,← assoc]
    exact h.transport x
  · unfold rel at *
    rw [rev,assoc,← assoc v⁻¹,linv,left]
    exact k
theorem inverse (h : rel t u v) : rel t u⁻¹ v⁻¹ := by
  have a := sym h
  unfold rel at *
  have b := a.transport u⁻¹
  rw [conjug,dual,assoc,assoc v⁻¹,rinv,right] at b
  rw [dual]; exact b

def S (t : G) : Setoid G := ⟨rel t, refl t, sym, trans⟩
def Q (t : G) := Quotient (S t)
def π (t : G) (g : G) : Q t := Quotient.mk (S t) g

instance instG (t : G) : Grp (Q t) where
  one := π t 1
  mul := Quotient.lift₂ (s₁:=S t) (s₂:=S t) (fun a b => π t (a*b))
    (fun _ _ _ _ h k => Quotient.sound (times h k))
  inv := Quotient.lift (s:=S t) (fun a => π t a⁻¹) (fun _ _ h => Quotient.sound (inverse h))
  assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro i j k
    exact congrArg (π t) (assoc i j k)
  left := by
    intro x
    refine Quotient.inductionOn x ?_
    exact fun i => congrArg (π t) (left i)
  right := by
    intro x
    refine Quotient.inductionOn x ?_
    exact fun i => congrArg (π t) (right i)
  rinv := by
    intro x
    refine Quotient.inductionOn x ?_
    exact fun i => congrArg (π t) (rinv i)
  linv := by
    intro x
    refine Quotient.inductionOn x ?_
    exact fun i => congrArg (π t) (linv i)

theorem kill (t : G) : π t t = 1 := by
  change π t t = π t 1
  apply Quotient.sound (s:=S t)
  change Normal t (t⁻¹*1)
  rw [right]
  exact (self t).inv

theorem get {g : G} (h : π t g = 1) : Normal t g := by
  have hh : rel t 1 g := Quotient.exact (s:=S t) (a:=1) (b:=g) h.symm
  unfold rel at hh
  rw [inv_unique (left 1),left] at hh
  exact hh

end Normal
end FourByFour.Strip
end FileClosure

/- Original file FreeWords.lean -/
section FileFreeWords
/- Free word utilities for the additional nine-tile computation.
   The symbols are nonzero signed subscripts. 0 is interpreted as the unit. -/
namespace FourByFour.Words
open FourByFour.Strip FourByFour.Strip.Grp
abbrev W := List Int
variable {G : Type} [Grp G]

def letter (f : Nat → G) (i : Int) : G :=
  if i=0 then 1 else if i<0 then (f i.natAbs)⁻¹ else f i.natAbs

def read (f : Nat → G) : W → G
  | [] => 1
  | a::u => letter f a * read f u
def bar (u : W) := u.reverse.map (fun i => -i)
def smart (x : Int) : W → W
  | [] => [x]
  | y :: w => if x = -y then w else x::y::w
def reduce (w : W) := w.foldr smart []

theorem letter_neg (f : Nat → G) (i : Int) : letter f (-i) = (letter f i)⁻¹ := by
  unfold letter
  rw [Int.natAbs_neg]
  split
  · rename_i h
    rw [show i=0 by omega,ite_eq_left rfl, inv_unique (left 1)]
  · split
    · rw [ite_eq_right (by omega : i≠0),ite_eq_right (by omega : ¬ i<0)]
    · rw [ite_eq_right (by omega : i≠0),ite_eq_left (by omega : i<0),dual]

theorem read_app (f : Nat → G) (u v : W) : read f (u++v) = read f u * read f v := by
  induction u with
  | nil => exact (left _).symm
  | cons a u ih => rw [List.cons_append,read,read,ih,assoc]

theorem read_bar (f : Nat → G) (u : W) : read f (bar u) = (read f u)⁻¹ := by
  induction u with
  | nil => exact (inv_unique (left 1)).symm
  | cons a u ih =>
    rw [show bar (a::u)=bar u ++ [-a] by simp [bar],read_app,ih,read,read,
      letter_neg,right,read,rev]

theorem read_smart (f : Nat → G) (x : Int) (v : W) :
    read f (smart x v) = letter f x * read f v := by
  cases v with
  | nil => rfl
  | cons a v =>
    rw [smart]
    split
    · rename_i h
      rw [h,letter_neg,read.eq_2 f a v,← assoc,linv,left]
    · rfl

theorem read_reduce (f : Nat → G) (w : W) : read f (reduce w) = read f w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change read f (smart i (reduce w)) = _
    rw [read_smart,ih,read]

theorem same (f : Nat → G) {u v : W} (h : reduce u = reduce v) : read f u=read f v :=
  (read_reduce f u).symm.trans ((congrArg (read f) h).trans (read_reduce f v))

def turn (w : W) (n : Nat) := w.drop n ++ w.take n
def polar (w : W) (b : Bool) := if b then bar w else w

def known (f : Nat → G) (w : W) : Prop := read f w = 1
theorem known.turn {f : Nat → G} {w : W} (h : known f w) (i : Nat) :
    known f (Words.turn w i) := by
  have eq := List.take_append_drop i w
  have hu : read f (w.take i) * read f (w.drop i) = 1 := by rw [← read_app,eq]; exact h
  unfold known Words.turn
  rw [read_app, ← inv_unique hu, linv]

theorem known.polar {f : Nat → G} {w : W} (h : known f w) (b : Bool) :
    known f (Words.polar w b) := by
  unfold known Words.polar
  split
  · rw [read_bar,show read f w=1 from h,inv_unique (left 1)]
  · exact h

theorem known.prod {f : Nat → G} {u v : W} (h : known f u) (k : known f v) :
    known f (u++v) := by unfold known at *; rw [read_app,h,left,k]

theorem known.conj {f : Nat → G} {u : W} (h : known f u) (q : W) :
    known f (bar q ++ u ++ q) := by
  unfold known at *
  rw [read_app,read_app,h,right,read_bar,linv]

theorem known.of_eq {f : Nat → G} {x y : W} (h : known f x) (e : reduce y = reduce x) :
    known f y := (same f e).trans h
end FourByFour.Words
end FileFreeWords

/- Original file Replay.lean -/
section FileReplay

/- Only previously verified equations can be used. -/

namespace FourByFour.Words
open FourByFour.Strip FourByFour.Strip.Grp
variable {G : Type} [Grp G] {f : Nat → G}

def orient (w : W) (key : Nat) := turn (polar w (key%2==1)) (key/2)

theorem known.orient {w : W} (h : known f w) (k : Nat) : known f (Words.orient w k) :=
  (h.polar _).turn _

/-- Binary lookup. Only the first n verified slots are in scope. -/
inductive Book
  | endB
  | branch (val : W) (even odd : Book)
def Book.get : Book → Nat → W
  | .endB, _ => []
  | .branch v l r, n =>
    if n=0 then [] else if n=1 then v else if n%2=0 then l.get (n/2) else r.get (n/2)

def Facts (f : Nat → G) (db : Book) (n : Nat) :=
  ∀ i, 0<i → i≤n → known f (db.get i)


def allowed (n i : Nat) : Bool := 0<i && i≤n

theorem pick {db : Book} {n i : Nat} (p : Facts f db n) (h : allowed n i = true) :
    known f (db.get i) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact p i h.1 h.2


theorem more {db : Book} {n : Nat} (p : Facts f db n) {w : W} (h : known f w)
    (e : w=db.get (n+1)) : Facts f db (n+1) := by
  intro i hi he
  by_cases g : i=n+1
  · rw [g,← e]; exact h
  · exact p i hi (by omega)


end FourByFour.Words
end FileReplay

/- Original file Reach.lean -/
section FileReach
/- Index bounds from words, with no assumed faithfulness of a permutation
   action. Reaching an element permits inverse letters as well. -/
namespace FourByFour.Words
open FourByFour.Strip FourByFour.Strip.Grp

abbrev Names := List Nat
def alphabet (n : Nat) := (List.range n).map (·+1)
def runs (A : Names) (w : W) := ∀ i∈w, i.natAbs ∈ A

variable {G : Type} [Grp G] {f : Nat → G} {A B : Names} {x y : G}
def Reach (f : Nat → G) (A : Names) (x : G) := ∃ w, runs A w ∧ read f w = x
def Bound (f : Nat → G) (A : Names) (m : Nat) :=
  ∃ out : List G, out.length ≤ m ∧ ∀ x, Reach f A x → x ∈ out

theorem Reach.unit : Reach f A 1 := ⟨[],by simp [runs],rfl⟩
theorem Reach.of_mem {i : Nat} (hi : i ∈ A) (hn : 0<i) : Reach f A (f i) := by
  refine ⟨[↑i],by simp [runs,hi],?_⟩
  rw [read,read,right]; simp [letter,Nat.ne_of_gt hn] <;> omega

theorem Reach.mul (p : Reach f A x) (q : Reach f A y) : Reach f A (x*y) := by
  obtain ⟨u,ha,rfl⟩ := p
  obtain ⟨v,hb,rfl⟩ := q
  refine ⟨u++v,?_,read_app f u v⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (ha i) (hb i)

theorem Reach.inv (p : Reach f A x) : Reach f A x⁻¹ := by
  obtain ⟨u,ha,rfl⟩ := p
  refine ⟨bar u,?_,read_bar f u⟩
  intro i hi
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp hi
  rw [Int.natAbs_neg]; exact ha j (List.mem_reverse.mp h)

end FourByFour.Words
end FileReach

/- Original file Presentation.lean -/
section FilePresentation
/- A group given by a finite presentation. Equality of words is
   equality under every group evaluation satisfying the listed laws.
   This gives the presented group itself, by its universal property. -/

namespace FourByFour.Book
open FourByFour.Strip FourByFour.Strip.Grp FourByFour.Words
variable {G H : Type} [Grp G] [Grp H]

structure Hom (G H : Type) [Grp G] [Grp H] where
  f : G → H
  prod : ∀ a b, f (a*b) = f a * f b

theorem Hom.unit (h : Hom G H) : h.f 1=1 := by
  have e := h.prod 1 1
  rw [left] at e
  exact lc (e.symm.trans (right _).symm)
theorem Hom.inv (h : Hom G H) (x : G) : h.f x⁻¹=(h.f x)⁻¹ := by
  apply Eq.symm
  exact inv_unique (by rw [← h.prod,rinv,h.unit])

def law (f : Nat → G) (r : Cell) := f r.1 * f r.2.1 = f r.2.2.1 * f r.2.2.2
structure Model (s : Catalogue) (f : Nat → G) : Prop where
  zero : f 0=1
  outside : ∀ i, i ∉ s.keys → f i=1
  equations : ∀ r ∈ s.rows, law f r

theorem Model.square {s : Catalogue} {f : Nat → G} (h : Model s f) {r : Cell}
    (e : s.licenses r=true) : law f r := by
  simp only [Catalogue.licenses,Bool.or_eq_true,List.contains_iff_mem] at e
  exact e.elim (h.equations r) (fun h' => Eq.symm (h.equations (flip r) h'))

namespace Catalogue
variable (s : Catalogue)
def rel (u v : W) := ∀ (G : Type) [Grp G] (f : Nat → G), Model s f → read f u=read f v
def setoid : Setoid W :=
  ⟨s.rel,fun _ _ _ _ _ => rfl,fun h _ _ f a => (h _ f a).symm,
    fun h k _ _ f a => (h _ f a).trans (k _ f a)⟩
def Group := Quotient s.setoid
def q (u : W) : s.Group := Quotient.mk s.setoid u
theorem together {u v : W} (h : s.rel u v) : s.q u=s.q v := Quotient.sound (s:=s.setoid) h

instance : Grp s.Group where
  one := s.q []
  mul := Quotient.lift₂ (s₁:=s.setoid) (s₂:=s.setoid) (fun a b => s.q (a++b))
    (by
      intro u v x y h k
      change s.rel u x at h
      change s.rel v y at k
      apply s.together
      intro A _ f a
      rw [read_app,read_app,h _ f a,k _ f a])
  inv := Quotient.lift (s:=s.setoid) (fun a => s.q (bar a))
    (by
      intro u v h
      change s.rel u v at h
      apply s.together
      intro A _ f a
      rw [read_bar,read_bar,h _ f a])
  assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro u v w
    exact congrArg s.q (List.append_assoc u v w)
  left := by
    intro a; refine Quotient.inductionOn a ?_; intro u; rfl
  right := by
    intro a; refine Quotient.inductionOn a ?_; intro u; exact congrArg s.q (List.append_nil u)
  linv := by
    intro a; refine Quotient.inductionOn a ?_; intro u
    apply s.together (u:=bar u++u) (v:=[])
    intro A _ f _
    rw [read_app,read_bar,linv];rfl
  rinv := by
    intro a; refine Quotient.inductionOn a ?_; intro u
    apply s.together (u:=u++bar u) (v:=[])
    intro A _ f _
    rw [read_app,read_bar,rinv];rfl

def eval {f : Nat → G} (h : Model s f) : Hom s.Group G where
  f := Quotient.lift (s:=s.setoid) (read f) (fun _ _ e => (show s.rel _ _ from e) _ f h)
  prod := by
    intro x y;refine Quotient.inductionOn₂ x y ?_
    exact fun u v => read_app f u v

def sym (i : Nat) : s.Group := s.q [↑i]
theorem read1 {f : Nat → G} (h : Model s f) (i : Nat) : read f [↑i] = f i := by
  rw [Words.read,Words.read,right]
  by_cases e : i=0
  · subst i;exact h.zero.symm
  · unfold letter;rw [ite_eq_right (by omega),ite_eq_right (by omega),Int.natAbs_natCast]

theorem symbol {f : Nat → G} (h : Model s f) (i : Nat) : (s.eval h).f (s.sym i)=f i :=
  s.read1 h i

theorem model : Model s s.sym where
  zero := by
    apply s.together (u:=[0]) (v:=[])
    intro A _ f _;rw [Words.read];exact left _
  outside := by
    intro i e
    apply s.together (u:=[↑i]) (v:=[])
    intro A _ f h
    rw [s.read1 h,h.outside i e];rfl
  equations := by
    rintro ⟨a,b,c,d⟩ hr
    change s.q ([(a:Int)]++[(b:Int)])=s.q ([(c:Int)]++[(d:Int)])
    apply s.together
    intro A _ f h
    rw [read_app,read_app,s.read1 h,s.read1 h,s.read1 h,s.read1 h]
    exact h.equations _ hr

theorem clear (i : Nat) : entry s.sym i=s.sym i := by
  unfold entry
  split
  · rename_i e; subst i; exact s.model.zero.symm
  · rfl

theorem reaches (x : s.Group) : Reach s.sym s.keys x := by
  refine Quotient.inductionOn x ?_
  intro w
  change Reach _ _ (s.q w)
  induction w with
  | nil => exact .unit
  | cons i w ih =>
    have he : s.q (i::w)=letter s.sym i*s.q w := by
      have e : s.q (i::w)=s.q [i]*s.q w := rfl
      rw [e]
      suffices z : s.q [i]=letter s.sym i by rw [z]
      unfold letter
      split
      · rename_i hi; subst i; exact s.model.zero
      · split
        · rename_i hi
          change s.q [i]=s.q (bar [↑i.natAbs])
          simp [bar,show -(i.natAbs:Int)=i by omega]
        · rename_i hi
          change s.q [i]=s.q [↑i.natAbs]
          rw [show (i.natAbs:Int)=i by omega]
    rw [he]
    refine Reach.mul ?_ ih
    unfold letter
    split
    · exact .unit
    · rename_i hn
      have hs : Reach s.sym s.keys (s.sym i.natAbs) := by
        by_cases hi : i.natAbs ∈ s.keys
        · exact Reach.of_mem hi (by omega)
        · rw [s.model.outside _ hi];exact .unit
      split
      · exact hs.inv
      · exact hs

theorem unique {f : Nat → G} (m : Model s f) (g : Hom s.Group G)
    (e : ∀ i, g.f (s.sym i)=f i) (x : s.Group) : g.f x=(s.eval m).f x := by
  induction s.reaches x with
  | intro w h =>
    obtain ⟨hw,rfl⟩ := h
    clear hw
    induction w with
    | nil => exact g.unit.trans (s.eval m).unit.symm
    | cons i w ih =>
      rw [Words.read,g.prod,(s.eval m).prod,ih]
      unfold letter
      split
      · rw [g.unit,(s.eval m).unit]
      · split
        · rw [g.inv,(s.eval m).inv,e,s.symbol]
        · rw [e,s.symbol]

end Catalogue
end FourByFour.Book
end FilePresentation

/- Original file Kernel.lean -/
section FileKernel
/- Eliminating the pure kernel modulo the single corner square. -/
namespace FourByFour.Strip
open Grp
variable {G : Type} [Grp G]

def Pure (a : Action G) (x : G) := ∀ i, a.act x i = i

theorem Action.undo (a : Action G) (x : G) (i : Nat) : a.act x⁻¹ (a.act x i) = i := by
  rw [← a.comp,rinv,a.unit]
theorem Action.redo (a : Action G) (x : G) (i : Nat) : a.act x (a.act x⁻¹ i) = i := by
  rw [← a.comp,linv,a.unit]
theorem Action.inj (a : Action G) (x : G) {i j : Nat} (e : a.act x i = a.act x j) : i = j :=
  (a.undo x i).symm.trans ((congrArg (a.act x⁻¹) e).trans (a.undo x j))

namespace Pure
variable {a : Action G} {x y t : G}
theorem one (a : Action G) : Pure a 1 := a.unit
theorem mul (u : Pure a x) (v : Pure a y) : Pure a (x*y) :=
  fun i => by rw [a.comp,u i,v i]
theorem inv (u : Pure a x) : Pure a x⁻¹ := fun i => by
  have h := a.undo x i
  rw [u i] at h; exact h
theorem shift (h : Pure a t) (x : G) : Pure a (conjug x t) := fun i => by
  rw [conjug,a.comp,a.comp,h _,a.redo]
theorem include_normal (h : Pure a t) (m : Normal t x) : Pure a x := by
  induction m with
  | one => exact one _
  | gen y => exact h.shift _
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ ih => exact ih.inv
end Pure

open Normal
def quotientAct (a : Action G) {t : G} (h : Pure a t) : Action (Q t) where
  act := Quotient.lift (s:=S t) a.act (by
    intro x y he
    have hp := h.include_normal (x:=x⁻¹*y) he
    funext i
    have hh := hp (a.act x i)
    rw [a.comp,a.undo] at hh
    exact hh.symm)
  unit := a.unit
  comp := by
    intro u v i
    refine Quotient.inductionOn₂ u v ?_
    intro x y; exact a.comp x y i

theorem Local.downstairs {v : Arc → G} (h : Local v) (t : G) : Local (π t ∘ v) := by
  constructor
  · exact fun g i l r ok => congrArg (π t) (h.straight g i l r ok)
  · exact fun g i m r s l a b ok => congrArg (π t) (h.swap0 g i m r s l a b ok)
  · exact fun g i u r s l a b ok => congrArg (π t) (h.swap1 g i u r s l a b ok)
  · exact fun g i u r s l a b ok => congrArg (π t) (h.swap2 g i u r s l a b ok)
  · exact fun g i l m r ok => congrArg (π t) (h.narrow g i l m r ok)

theorem Made.downstairs {v : Arc → G} {x : G} (h : Made v x) (t : G) :
    Made (π t ∘ v) (π t x) := by
  induction h with
  | empty => exact .empty
  | down ht => exact .down ht
  | mul _ _ ih jh => exact .mul ih jh
  | inv _ ih => exact .inv ih

/-- The abstract input from unlabelled edge paths. Use the paths along
the snake to identify each vertex with the base vertex. -/
structure BoardGroup (G : Type) [Grp G] where
  v : Arc → G
  pos : Action G
  loc : Local v
  dis : Diamonds v
  tracks : Acts pos v
  generates : ∀ g, Made v g

theorem swap_swap (i k : Nat) : swapAt i (swapAt i k) = k := by
  unfold swapAt
  repeat' first | split | omega

namespace BoardGroup
variable (b : BoardGroup G)
def corner := b.v (cut 65340 2)
def loop := b.corner * b.corner

theorem corner_perm (i : Nat) : b.pos.act b.corner i = swapAt 1 i := by
  unfold corner
  exact (b.tracks _ (by decide +kernel : Ok (cut 65340 2)) i).trans (single_rank 1 i)

theorem pure_loop : Pure b.pos b.loop := fun i => by
  rw [loop,b.pos.comp,b.corner_perm,b.corner_perm,swap_swap]

theorem normal_iff {g : G} : Normal b.loop g ↔ Pure b.pos g := by
  refine ⟨b.pure_loop.include_normal,?_⟩
  intro h
  have hl := b.loc.downstairs b.loop
  have hd : Diamonds (π b.loop ∘ b.v) :=
    fun _ _ _ he => congrArg (π b.loop) (b.dis _ _ _ he)
  have ha : Acts (quotientAct b.pos b.pure_loop) (π b.loop ∘ b.v) :=
    fun _ he k => b.tracks _ he k
  have hq := twelve_quotient hl hd ha (kill b.loop) ((b.generates g).downstairs b.loop)
    (fun i _ _ => h i)
  exact Normal.get hq

end BoardGroup
#print axioms BoardGroup.normal_iff
end FourByFour.Strip
end FileKernel

/- Original file Abelian.lean -/
section FileAbelian
/- Universal abelian quotient of the pure subgroup. Its elements are
   pure elements modulo equality under all abelian readings. -/
namespace FourByFour.Book
open FourByFour.Strip FourByFour.Strip.Grp

variable {G H : Type} [Grp G] [Grp H] (p : Action G)
structure Observer (p : Action G) (H : Type) [Grp H] where
  ab : ∀ x y : H, Comm x y
  see : G → H
  join : ∀ x y, Pure p x → Pure p y → see (x*y)=see x * see y

namespace Observer
variable {p}
theorem unit (a : Observer p H) : a.see 1=1 := by
  have h := a.join 1 1 p.unit p.unit
  rw [left] at h
  exact lc (h.symm.trans (right _).symm)
theorem neg (a : Observer p H) (x : G) (hx : Pure p x) : a.see x⁻¹=(a.see x)⁻¹ := by
  apply Eq.symm; apply inv_unique
  rw [← a.join x _ hx hx.inv,rinv,a.unit]
end Observer

namespace Ab
abbrev Loop := {x : G // Pure p x}
def rel (x y : Loop p) : Prop := ∀ (A : Type) [Grp A] (f : Observer p A), f.see x.val=f.see y.val
def setoid : Setoid (Loop p) :=
  ⟨rel p,fun _ _ _ _ => rfl,fun h _ _ f => (h _ f).symm,
    fun h k _ _ f => (h _ f).trans (k _ f)⟩
def Group := Quotient (setoid p)
def box (x : G) (h : Pure p x) : Group p := Quotient.mk (setoid p) ⟨x,h⟩

theorem eq {x y : G} {hx : Pure p x} {hy : Pure p y}
    (h : ∀ (A : Type) [Grp A] (a : Observer p A), a.see x=a.see y) :
    box p x hx = box p y hy := Quotient.sound (s:=setoid p) h

instance : Grp (Group p) where
  one := box p 1 p.unit
  mul := Quotient.lift₂ (s₁:=setoid p) (s₂:=setoid p)
    (fun x y => box p (x.val*y.val) (x.property.mul y.property))
    (by
      intro a b c d h k
      change rel p a c at h; change rel p b d at k
      apply eq
      intro A _ f
      rw [f.join _ _ a.property b.property,f.join _ _ c.property d.property,h _ f,k _ f])
  inv := Quotient.lift (s:=setoid p) (fun x => box p x.val⁻¹ x.property.inv)
    (by
      intro a b h
      change rel p a b at h
      apply eq
      intro A _ f
      rw [f.neg _ a.property,f.neg _ b.property,h _ f])
  assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    apply eq p (x:=a.val*b.val*c.val) (y:=a.val*(b.val*c.val))
    intros; rw [assoc]
  left := by
    intro x;refine Quotient.inductionOn x ?_;intro a
    apply eq p (x:=1*a.val) (y:=a.val)
    intros;rw [left]
  right := by
    intro x;refine Quotient.inductionOn x ?_;intro a
    apply eq p (x:=a.val*1) (y:=a.val)
    intros;rw [right]
  linv := by
    intro x;refine Quotient.inductionOn x ?_;intro a
    apply eq p (x:=a.val⁻¹*a.val) (y:=1)
    intros;rw [linv]
  rinv := by
    intro x;refine Quotient.inductionOn x ?_;intro a
    apply eq p (x:=a.val*a.val⁻¹) (y:=1)
    intros;rw [rinv]

theorem comm (x y : Group p) : Comm x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  apply eq p (x:=a.val*b.val) (y:=b.val*a.val)
  intro A _ f
  rw [f.join _ _ a.property b.property,f.join _ _ b.property a.property]
  exact f.ab _ _

noncomputable def take (g : G) : Group p := by
  classical
  exact if h : Pure p g then box p g h else 1

theorem take_box (g : G) (h : Pure p g) : take p g=box p g h := by
  unfold take; rw [dite_eq_left h]

theorem combine (x y : G) (a : Pure p x) (b : Pure p y) :
    take p (x*y)=take p x * take p y := by
  rw [take_box _ _ (a.mul b),take_box _ _ a,take_box _ _ b]; rfl

theorem onto (z : Group p) : ∃ g, Pure p g ∧ take p g=z := by
  refine Quotient.inductionOn z ?_
  intro x; exact ⟨x.val,x.property,take_box _ _ x.property⟩

def descend (a : Observer p H) : Hom (Group p) H where
  f := Quotient.lift (s:=setoid p) (fun x => a.see x.val)
    (fun _ _ h => (show rel p _ _ from h) _ a)
  prod := by
    intro x y; refine Quotient.inductionOn₂ x y ?_
    exact fun a' b' => a.join _ _ a'.property b'.property

theorem computes (a : Observer p H) (g : G) (h : Pure p g) :
    (descend p a).f (take p g)=a.see g := by rw [take_box _ _ h];rfl

theorem unique (a : Observer p H) (f : Hom (Group p) H)
    (e : ∀ g, Pure p g → f.f (take p g)=a.see g) (x : Group p) :
    f.f x=(descend p a).f x := by
  obtain ⟨g,h,rfl⟩ := onto p x
  rw [computes _ _ g h,e g h]

end Ab
end FourByFour.Book
end FileAbelian

/- Original file Trace.lean -/
section FileTrace
/- An integral crossed coordinate system. Input ranks are ordered.
   Products compose permutations and add coordinates on transported
   pairs. Restriction to the pure subgroup gives integer homomorphisms. -/
namespace FourByFour.Book
open FourByFour.Strip FourByFour.Strip.Grp

structure Trace where
  step : Nat → Nat
  back : Nat → Nat
  charge : Nat → Nat → Int
  before : ∀ k, back (step k)=k
  after : ∀ k, step (back k)=k

namespace Trace
theorem ext {a b : Trace} (f : ∀ k, a.step k=b.step k)
    (h : ∀ i j, a.charge i j=b.charge i j) : a=b := by
  have g : a.back=b.back := by
    funext k
    exact (b.before _).symm.trans (by rw [← f,a.after])
  have q := funext f
  have r := funext fun i => funext (h i)
  cases a; cases b; congr

def zero : Trace := ⟨id,id,fun _ _ => 0,fun _ => rfl,fun _ => rfl⟩
def add (a b : Trace) : Trace where
  step i := b.step (a.step i)
  back i := a.back (b.back i)
  charge i j := a.charge i j + b.charge (a.step i) (a.step j)
  before := by intro k;rw [b.before,a.before]
  after := by intro k;rw [a.after,b.after]

def neg (a : Trace) : Trace :=
  ⟨a.back,a.step,fun i j => -a.charge (a.back i) (a.back j),a.after,a.before⟩

instance : Grp Trace where
  one := zero
  mul := add
  inv := neg
  assoc a b c := ext (fun _ => rfl) (fun _ _ => Int.add_assoc ..)
  left a := ext (fun _ => rfl) (fun _ _ => Int.zero_add _)
  right a := ext (fun _ => rfl) (fun _ _ => Int.add_zero _)
  linv a := ext a.after (fun _ _ => Int.add_left_neg _)
  rinv a := ext a.before (by
    intro i j
    change a.charge i j + -a.charge (a.back (a.step i)) (a.back (a.step j))=0
    rw [a.before,a.before,Int.add_right_neg])

theorem step_prod (a b : Trace) (i : Nat) : (a*b).step i=b.step (a.step i) := rfl
theorem step_inv (a : Trace) (i : Nat) : a⁻¹.step i=a.back i := rfl
theorem weight_prod (a b : Trace) (i j : Nat) :
    (a*b).charge i j=a.charge i j+b.charge (a.step i) (a.step j) := rfl
theorem weight_inv (a : Trace) (i j : Nat) :
    a⁻¹.charge i j= -a.charge (a.back i) (a.back j) := rfl

def undoStep (p q k : Nat) := if k=q then p else if p≤k ∧ k<q then k+1 else k
def cross (g p q i j : Nat) : Int :=
  if g=1 then (if j=p ∧ p<i ∧ i≤q then -1 else 0)
  else (if i=p ∧ p<j ∧ j≤q then 1 else 0)

def hop (g p q : Nat) : Trace :=
  if h : p≤q then
    ⟨rankMove p q,undoStep p q,cross g p q,
      by intro k; unfold rankMove undoStep;repeat' first | split | omega,
      by intro k; unfold rankMove undoStep;repeat' first | split | omega⟩
  else 1

theorem fixed (p : Nat) : hop 0 p p=1 := by
  rw [hop,dite_eq_left (Nat.le_refl _)]
  apply ext
  · intro i; change rankMove p p i=i; unfold rankMove;split <;> repeat' first | split | omega
  · intro i j;change cross 0 p p i j=0;simp [cross]

def Small (a : Trace) (n : Nat) : Prop :=
  (∀ i, n<i → a.step i=i) ∧ (∀ i j, n<i ∨ n<j → a.charge i j=0)

theorem Small.mul {a b : Trace} {n : Nat} (ha : Small a n) (hb : Small b n) :
    Small (a*b) n := by
  constructor
  · intro i h;rw [step_prod,ha.1 i h,hb.1 _ h]
  · intro i j h
    have h' : n<a.step i ∨ n<a.step j := by
      rcases h with u|u
      · rw [ha.1 i u];exact Or.inl u
      · rw [ha.1 j u];exact Or.inr u
    rw [weight_prod,ha.2 _ _ h,hb.2 _ _ h'];rfl

theorem local_hop (g p q n : Nat) (e : q≤n) : Small (hop g p q) n := by
  unfold hop
  split
  · constructor
    · intro i h; dsimp;unfold rankMove;repeat' first | split | omega
    · intro i j h;dsimp;unfold cross;repeat' first | split | rfl | omega
  · exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

def same (n : Nat) (a b : Trace) :=
  (List.range (n+1)).all fun i =>
    a.step i == b.step i && (List.range (n+1)).all (fun j => a.charge i j == b.charge i j)

theorem same_sound (n : Nat) (a b : Trace) (ha : Small a n) (hb : Small b n)
    (h : same n a b=true) : a=b := by
  simp only [same,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.mem_range] at h
  apply ext
  · intro i
    by_cases e : n<i
    · rw [ha.1 i e,hb.1 i e]
    exact (h i (by omega)).1
  · intro i j
    by_cases e : n<i ∨ n<j
    · rw [ha.2 i j e,hb.2 i j e]
    exact (h i (by omega)).2 j (by omega)
end Trace

variable {G : Type} [Grp G]
def coordinates (t : Hom G Trace) : Action G where
  act g := (t.f g).step
  unit := by intro i;rw [t.unit];rfl
  comp := by intro g h i;rw [t.prod];rfl

theorem transported (t : Hom G Trace) (a b : G) (e : Pure (coordinates t) b)
    (i j : Nat) : (t.f (conjug a b)).charge i j =
      (t.f b).charge ((t.f a).back i) ((t.f a).back j) := by
  have he : ∀ u, (t.f b).step u=u := e
  rw [conjug,t.prod,t.prod,t.inv,Trace.weight_prod,Trace.weight_prod,Trace.weight_inv,
    Trace.step_prod,Trace.step_prod,Trace.step_inv,Trace.step_inv,he,he]
  omega

structure Z where
  get : Int

instance : Grp Z where
  one := ⟨0⟩
  mul x y := ⟨x.get+y.get⟩
  inv x := ⟨-x.get⟩
  assoc a b c := congrArg Z.mk (Int.add_assoc a.get b.get c.get)
  left a := congrArg Z.mk (Int.zero_add a.get)
  right a := congrArg Z.mk (Int.add_zero a.get)
  linv a := congrArg Z.mk (Int.add_left_neg a.get)
  rinv a := congrArg Z.mk (Int.add_right_neg a.get)

def watch (t : Hom G Trace) (i j : Nat) : Observer (coordinates t) Z where
  ab x y := congrArg Z.mk (Int.add_comm x.get y.get)
  see g := ⟨(t.f g).charge i j⟩
  join := by
    intro g h hg _
    have he : ∀ k, (t.f g).step k=k := hg
    rw [t.prod,Trace.weight_prod,he,he];rfl

def observe (t : Hom G Trace) (z : Ab.Group (coordinates t)) (i j : Nat) :=
  ((Ab.descend _ (watch t i j)).f z).get

theorem observe_prod (t : Hom G Trace) (x y : Ab.Group (coordinates t)) (i j : Nat) :
    observe t (x*y) i j = observe t x i j + observe t y i j := by
  unfold observe; rw [Hom.prod];rfl

theorem value (t : Hom G Trace) {g : G} (e : Pure (coordinates t) g) (i j : Nat) :
    observe t (Ab.take _ g) i j = (t.f g).charge i j := by
  unfold observe;rw [Ab.computes _ _ g e];rfl

end FourByFour.Book
end FileTrace

/- Original file Change.lean -/

section FileChange

namespace FourByFour.Words
open FourByFour.Strip FourByFour.Strip.Grp
variable {G : Type} [Grp G] {f : Nat → G}


def seedCheck (root : List W) (db : Book) : Nat → List Nat → Bool
  | _, [] => true
  | i, k::l => (orient (root[i]?.getD []) k == db.get (i+1)) && seedCheck root db (i+1) l

theorem seed {root : List W} {db : Book} {n : Nat} {l : List Nat}
    (h : ∀ w∈root, known f w) (p : Facts f db n)
    (chk : seedCheck root db n l = true) : Facts f db (n+l.length) := by
  induction l generalizing n with
  | nil => exact p
  | cons a w ih =>
    rw [seedCheck,Bool.and_eq_true] at chk
    have hx : known f (root[n]?.getD []) := by
      cases hh : root[n]? with
      | none => rfl
      | some v => exact h _ (List.mem_of_getElem? hh)
    rw [List.length_cons,show n + (w.length+1)=n+1+w.length by omega]
    exact ih (more p (hx.orient a) (eq_of_beq chk.1)) chk.2

end FourByFour.Words
end FileChange
