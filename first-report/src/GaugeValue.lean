/- The abelian group of labelled slide loops, with the additive API
   used by Mathlib. An edge cost sums the based values of its darts.
   This file uses no information about the classification of braids. -/
import LoopsAndCycles
import LocalFlat

noncomputable section
namespace LabelledSquare.Reading
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open FourByFour.Strip FourByFour.Census
open Corners Box

variable {n : ℕ} (o : Origin n)
abbrev Allowed (n : ℕ) := FourByFour.Motion.admitN n

structure Values (o : Origin n) where
  elem : o.H

theorem Values.ext {o : Origin n} {x y : Values o} (e : x.elem=y.elem) : x=y := by
  cases x; cases y; congr

instance : Zero (Values o) := ⟨⟨1⟩⟩
instance : Add (Values o) := ⟨fun x y => ⟨x.elem*y.elem⟩⟩
instance : Neg (Values o) := ⟨fun x => ⟨x.elem⁻¹⟩⟩
instance : AddCommGroup (Values o) where
  add_assoc x y z := Values.ext (Grp.assoc x.elem y.elem z.elem)
  add_comm x y := Values.ext (o.ab x.elem y.elem)
  add_zero x := Values.ext (Grp.right x.elem)
  zero_add x := Values.ext (Grp.left x.elem)
  neg_add_cancel x := Values.ext (Grp.linv x.elem)
  nsmul := nsmulRec
  zsmul := zsmulRec

def take (hn : Allowed n) (s : FourByFour.Board) (p : List Move) : Values o :=
  ⟨o.flux hn (traceLine s p)⟩

variable {s t : FourByFour.Board} {w v : List Move} (hn : Allowed n)

theorem take_add (e : play s w=some t) (v : List Move) :
    take o hn s (w++v) = take o hn s w + take o hn t v := by
  unfold take
  rw [walkSum e,o.flux_app];rfl

theorem take_equal (e : Same n (traceLine s w) (traceLine s v)) :
    take o hn s w = take o hn s v := Values.ext (o.flux_same hn e)

theorem take_loop (e : play o.home w=some o.home) :
    take o hn o.home w=⟨o.box e⟩ :=
  Values.ext (o.flux_loop hn e)

theorem take_zero (s : FourByFour.Board) : take o hn s []=0 := rfl

def costAxis (a : D n) (x y : V n) : Values o :=
  if x=y then 0 else take o hn (Corners.list x) (one a x y)

variable {c : DF n} {x y z r : V n} {a b : D n}

theorem good (h : At c x) : FourByFour.Motion.Good (Corners.list x) := by
  constructor
  · apply List.nodup_ofFn.mpr
    intro i j e
    by_contra ne
    exact h.different h ne e
  · intro i hi
    obtain ⟨d,rfl⟩ := List.mem_ofFn.mp hi
    exact h.num_lt _

theorem legal (hx : At c x) (hy : At c y) (g : Off a x y) (ne : x≠y) :
    Legal n (Corners.list x) (num x a.1) (num y a.1) :=
  (unstep (good hx) (by simp [Corners.list]) (step_play hx hy g ne)).1

theorem axis_rev (hx : At c x) (hy : At c y) (g : Off a x y) :
    costAxis o hn a y x = -costAxis o hn a x y := by
  by_cases e : x=y
  · subst y; simp [costAxis]
  rw [costAxis,costAxis,ite_eq_right e,ite_eq_right (Ne.symm e)]
  have k := legal hx hy g e
  have eq : take o hn (Corners.list x) (one a x y ++ one a y x) = take o hn (Corners.list x) [] :=
    take_equal o hn (.cancel k)
  rw [take_add o hn (step_play hx hy g e),take_zero] at eq
  exact (neg_eq_of_add_eq_zero_right eq).symm

theorem axis_line (hx : At c x) (hy : At c y) (hz : At c z)
    (g : Off a x y) (k : Off a y z) :
    costAxis o hn a x z=costAxis o hn a x y + costAxis o hn a y z := by
  have h (x : V n) : costAxis o hn a x x=0 := by simp [costAxis]
  rcases hx.two hy hz a with f|f|f
  · rw [g.eq f,h,zero_add]
  · rw [k.eq f,h,add_zero]
  · have q := (g.trans k).eq f
    subst z; rw [h,axis_rev o hn hx hy g,add_neg_cancel]

theorem parallel_paths (hx : At c x) (hy : At c y) (hr : At c r)
    (ab : a.1≠b.1) (g : Off a x y) (h : Off b y z)
    (j : Off b x r) (k : Off a r z) (l : x≠y) (m : x≠r) :
    take o hn (Corners.list x) (one a x y ++ one b y z) =
      take o hn (Corners.list x) (one b x r ++ one a r z) := by
  apply take_equal
  unfold one
  rw [← off_num g ab.symm,← off_num k ab.symm,← off_num j ab,← off_num h ab]
  exact .square (legal hx hy g l) (legal hx hr j m) (hx.different hx ab) (hy.different hr ab)

end LabelledSquare.Reading
