import GroupLogic
noncomputable section

/- A replay of two-parent consequences. -/
section FileSplice
/- A small alternative replay for checked equation hints. Every transformation
   is justified under group evaluation. No reduction-normal-form assumption
   on the supplied words is made. If the fast replay does not produce a
   requested word literally, the certificate fails. -/
namespace FourByFour.Words.Splice
open FourByFour.Strip FourByFour.Strip.Grp
variable {G : Type} [Grp G] {f : Nat → G}

/-- Cyclic reduction is only needed when a cut is requested. -/
def finish (w : W) (k : Nat) : W :=
  if k=0 then w else reduce (turn w k)

theorem finish_ok {w : W} (h : known f w) (k : Nat) :
    known f (finish w k) := by
  unfold finish
  split
  · exact h
  · exact (read_reduce _ _).trans (h.turn k)

def twist (w : W) (key : Nat) :=
  if key = 0 then w else if key = 1 then bar w else orient w key

theorem twist_ok {w : W} (h : known f w) (k : Nat) : known f (twist w k) := by
  unfold twist
  split
  · exact h
  · split
    · exact h.polar true
    · exact h.orient k

/-- Left multiplication by an inverse. No intermediate inverse list. -/
def invJoin (w a : W) : W := w.foldl (fun t i => smart (-i) t) a

theorem inv_ok (w a : W) : read f (invJoin w a) = (read f w)⁻¹ * read f a := by
  induction w generalizing a with
  | nil => rw [read,inv_unique (left 1),left]; rfl
  | cons x w ih =>
    change read f (invJoin w (smart (-x) a))=_
    rw [ih,read_smart,letter_neg,read,rev,assoc]

def rewriteFast (u v : W) (a b k : Nat) :=
  finish (invJoin (twist v b) (twist u a)) k

theorem rewrite_ok {u v : W} (x : known f u) (y : known f v) (a b k : Nat) :
    known f (rewriteFast u v a b k) := by
  apply finish_ok
  unfold known
  rw [inv_ok,show read f (twist v b)=1 from twist_ok y b,
      inv_unique (left 1),left]
  exact twist_ok x a

structure Link where
  first : Nat
  second : Nat
  turn₁ : Nat
  turn₂ : Nat
  trim : Nat
  turn₃ : Nat

def make (db : Book) (n : Nat) (k : Link) : W :=
  if allowed n k.first && allowed n k.second then
    twist (rewriteFast (db.get k.first) (db.get k.second) k.turn₁ k.turn₂ k.trim) k.turn₃
  else []

theorem generated {db : Book} {n : Nat} (p : Facts f db n) (k : Link) :
    known f (make db n k) := by
  unfold make
  split
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact twist_ok (rewrite_ok (pick p a) (pick p b) _ _ _) _
  · rfl

def certify (db : Book) : Nat → List Link → Bool
  | _, [] => true
  | n, q::l => (make db n q == db.get (n+1)) && certify db (n+1) l

theorem certify_sound {db : Book} {n : Nat} (p : Facts f db n) {l : List Link}
    (h : certify db n l=true) : Facts f db (n+l.length) := by
  induction l generalizing n with
  | nil => exact p
  | cons q l ih =>
    rw [certify,Bool.and_eq_true] at h
    have t := ih (more p (generated p q) (eq_of_beq h.1)) h.2
    rw [List.length_cons,show n + (l.length + 1) = n+1+l.length by omega]
    exact t

def matchesRow (db : Book) (n : Nat) (u v : W) (i r : Nat) (p : W) :=
  allowed n i && reduce (u++bar v) == reduce (bar p ++ twist (db.get i) r ++ p)

theorem extract {db : Book} {n : Nat} (h : Facts f db n) (u v : W) (i r : Nat) (p : W)
    (c : matchesRow db n u v i r p=true) : read f u=read f v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp c
  have k : known f (u++bar v) :=
    ((twist_ok (pick h a) r).conj p).of_eq (eq_of_beq b)
  unfold known at k
  rw [read_app,read_bar] at k
  exact rc (a:=(read f v)⁻¹) (k.trans (rinv _).symm)

#print axioms certify_sound
#print axioms extract
end FourByFour.Words.Splice
end FileSplice
