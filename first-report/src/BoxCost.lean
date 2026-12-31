/- A local square test implies the triangle law on the vertices of a box.
   The actual integration order is fixed once, independently of the box.
   Only the box containing an individual triangle is needed in the proof. -/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Basic

namespace LabelledSquare.Box
variable {D : Type} [DecidableEq D] {A : Type} [AddCommGroup A]
abbrev Vtx (D : Type) := D → ℕ
abbrev Fee (D A : Type) := D → Vtx D → Vtx D → A

def Off (d : D) (x y : Vtx D) := ∀ k, k≠d → x k=y k

def put (x : Vtx D) (d : D) (u : ℕ) : Vtx D := fun i => if i=d then u else x i

theorem put_off (x : Vtx D) (d : D) (u : ℕ) : Off d x (put x d u) :=
  fun i h => by simp [put,h]

@[simp] theorem at_put (x : Vtx D) (d : D) (u : ℕ) : put x d u d=u := by simp [put]

variable {x y z : Vtx D} {a b : D}

theorem Off.eq (h : Off a x y) (f : x a=y a) : x=y := by
  funext k
  by_cases g : k=a
  · exact g.symm ▸ f
  · exact h k g

theorem Off.put_same (h : Off a x y) (u : ℕ) : put x a u=put y a u := by
  funext k
  by_cases g : k=a
  · subst k; simp
  · simp [put,g,h k g]

theorem Off.other (h : Off a x y) (b : D) (v : ℕ) : Off a (put x b v) (put y b v) := by
  intro k g
  simp only [put,h k g]

omit [DecidableEq D] in
theorem Off.symm (h : Off a x y) : Off a y x := fun k g => (h k g).symm

omit [DecidableEq D] in
theorem Off.trans (h : Off a x y) (g : Off a y z) : Off a x z :=
  fun k n => (h k n).trans (g k n)

/-- A coordinate box, and flatness on its axes and squares. -/
structure Flat (B : Vtx D → Prop) (f : Fee D A) : Prop where
  replace : ∀ {x y}, B x → B y → ∀ a, B (put x a (y a))
  line : ∀ {x y z a}, B x → B y → B z → Off a x y → Off a y z →
    f a x z = f a x y + f a y z
  face : ∀ {x y r z a b}, B x → B y → B r → B z → a≠b →
    Off a x y → Off b y z → Off b x r → Off a r z →
    f a x y + f b y z = f b x r + f a r z

def cost (f : Fee D A) (x y : Vtx D) : List D → A
  | [] => 0
  | a::l => f a x (put x a (y a)) + cost f (put x a (y a)) y l

def atEnd (x y : Vtx D) : List D → Vtx D
  | [] => x
  | a::l => atEnd (put x a (y a)) y l

theorem end_apply (x y : Vtx D) (l : List D) (k : D) :
    atEnd x y l k = if k∈l then y k else x k := by
  induction l generalizing x with
  | nil => simp [atEnd]
  | cons a l ih =>
    rw [atEnd,ih]
    unfold put
    by_cases e : k=a <;> simp [e]

variable {B : Vtx D → Prop} {f : Fee D A}

theorem Flat.step (h : Flat B f) (hx : B x) (hy : B y) (hz : B z)
    (df : Off a x y) {l : List D} (inL : a∈l) :
    cost f x z l=f a x y + cost f y z l := by
  induction l generalizing x y with
  | nil => contradiction
  | cons b l ih =>
    by_cases ab : a=b
    · subst b
      rw [cost,cost,← df.put_same,h.line hx hy (h.replace hx hz a) df
        (df.symm.trans (put_off _ _ _)),add_assoc]
    · have g := ih (h.replace hx hz b) (h.replace hy hz b)
        (df.other b (z b)) ((List.mem_cons.mp inL).resolve_left ab)
      have d := h.face hx hy (h.replace hx hz b) (h.replace hy hz b) ab df
         (put_off _ _ _) (put_off _ _ _) (df.other b (z b))
      rw [cost,cost,g,← add_assoc,← d,add_assoc]

theorem Flat.along (h : Flat B f) (hx : B x) (hy : B y) (hz : B z)
    (all : List D) (ha : ∀ d, d∈all) (l : List D) :
    cost f x z all=cost f x y l+cost f (atEnd x y l) z all := by
  induction l generalizing x with
  | nil => simp [atEnd,cost]
  | cons d l ih =>
    have hd := h.replace hx hy d
    rw [cost,atEnd,h.step hx hd hz (put_off _ _ _) (ha d),ih hd,add_assoc]

noncomputable def connect [Fintype D] (f : Fee D A) (x y : Vtx D) : A :=
  cost f x y Finset.univ.toList

variable [Fintype D]
theorem Flat.triangle (h : Flat B f) (hx : B x) (hy : B y) (hz : B z) :
    connect f x z = connect f x y + connect f y z := by
  let l : List D := Finset.univ.toList
  have hm (d : D) : d∈l := by simp [l]
  have e : atEnd x y l = y := funext fun d => by rw [end_apply,ite_eq_left (hm d)]
  have z' := h.along hx hy hz l hm l
  rw [e] at z'
  exact z'

theorem Flat.zero (h : Flat B f) (hx : B x) : connect f x x=0 := by
  have e := h.triangle hx hx hx
  exact add_left_cancel (show connect f x x+connect f x x=connect f x x+0 by
    rw [add_zero];exact e.symm)

theorem Flat.edge (h : Flat B f) (hx : B x) (hy : B y) (d : Off a x y) :
    connect f x y = f a x y := by
  have e : connect f x y = f a x y + connect f y y :=
    h.step hx hy hy d (by simp)
  rw [e,h.zero hy,add_zero]

#print axioms Flat.triangle
end LabelledSquare.Box
