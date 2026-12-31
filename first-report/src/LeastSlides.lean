/- Sharp lower bound in the unit-slide model. The estimate holds at
   every initial labelled position, without a winding assumption. -/
import SixSteps
import StarClass

noncomputable section
open CategoryTheory
namespace LabelledSquare.Shortest
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Motion Realize LabelledSquare.Hex LabelledSquare.Hull
open LabelledSquare.Statement
variable {n : ℕ} {s t : FourByFour.Board} {p : Sites n} {w : List Move}

theorem flat : Hex.Flat (price (n:=n)) where
  cancel := price_cancel
  square := fun a b c d u v j k => price_square a b d c u v j k

theorem walk (g : FourByFour.Motion.Good s) (z : s.length=n) (e : play s w=some t) :
    Hex.Walk price (code n s) (code n t) w.length (Realize.count n s w) := by
  induction w generalizing s with
  | nil =>
    have v : s=t := Option.some.inj e
    subst t
    exact .stay (code_valid g z)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,h₁,h₂,u⟩ := Winding.legal_cons e
    have v : Legal n s a b := ⟨g,z,adj,h₁,h₂⟩
    simp only [Realize.count,Realize.sum,traceLine,List.map_cons,List.sum_cons,token,Dart.dst]
    exact .cons (code_valid g z) (next_play v) (ih v.valid v.size' u)

theorem short_sum (g : FourByFour.Motion.Good s) (z : s.length=n)
    (e : play s w=some s) (len : w.length<8) : Realize.count n s w=0 :=
  Hex.short flat (walk g z e) len

def grid (h : OnBoard p s) (e : play s w=some s) :
    Singular.R ⟶ (integral 1).obj (TopCat.of (DF n)) :=
  Singular.loopClass (X:=TopCat.of (DF n)) (gridLoop h e).toContinuousMap
    ((gridLoop h e).source.trans (gridLoop h e).target.symm)

def classOf (h : OnBoard p s) (e : play s w=some s) :
    Singular.R ⟶ (integral 1).obj (TopCat.of (Squares n)) :=
  grid h e ≫ (integral 1).map (inc n) ≫ (integral 1).map (toSquares n)

theorem short_grid (h : OnBoard p s) (full : List.ofFn p=s)
    (e : play s w=some s) (len : w.length<8) : grid h e=0 := by
  have good : FourByFour.Motion.Good s := by
    rw [←full]
    constructor
    · exact List.nodup_ofFn.mpr h.inj
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact h.bound j
  have z : s.length=n := by rw [←full,List.length_ofFn]
  apply (cancel_mono ((Singular.K (TopCat.of (DF n))).homologyι 1)).mp
  erw [Limits.zero_comp]
  exact (in_chains h full e).trans (short_sum good z e len)

theorem vanishes (h : OnBoard p s) (full : List.ofFn p=s)
    (e : play s w=some s) (len : w.length<8) : classOf h e=0 := by
  rw [classOf,short_grid h full e len,Limits.zero_comp]

def WitnessLength (n k : ℕ) : Prop :=
  ∃ (p : Sites n) (s : FourByFour.Board) (h : OnBoard p s) (w : List Move)
    (e : play s w=some s), List.ofFn p=s ∧ w.length=k ∧
    classOf h e (1:ℤ) ≠ 0 ∧ (integral 1).map (takeCentres n) (classOf h e (1:ℤ))=0

/-- The eight-slide word is shortest over all legal initial boards and
    label orders for a nonzero integral class killed by taking centres. -/
theorem eight_is_least : IsLeast {k : ℕ | WitnessLength 13 k} 8 := by
  constructor
  · refine ⟨Thirteen.labels,start,Thirteen.board,CrossWord.steps,CrossWord.legal,
       Thirteen.list_labels,rfl,Eight.classification.2.2.1,?_⟩
    exact congrArg (fun u : Singular.R ⟶ Projection.PointH 13 => u (1:ℤ)) Eight.dies
  · rintro k ⟨p,b,h,u,l,full,rfl,ne,_⟩
    by_contra! bad
    apply ne
    rw [vanishes h full l bad]
    rfl

#print axioms vanishes
#print axioms eight_is_least
end LabelledSquare.Shortest
