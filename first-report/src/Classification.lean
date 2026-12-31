/- The two integral first singular homology groups. No identification
   with a group presentation, cellular homology or covering argument
   is an external premise. -/
import Comparison
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory
namespace LabelledSquare.Classification
open FourByFour FourByFour.Compression Reading Realize Statement

def additive {X Y : AddCommGrpCat.{0}} (e : X ≅ Y) : X ≃+ Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun g : X ⟶ X => g x) e.hom_inv_id
  right_inv y := congrArg (fun g : Y ⟶ Y => g y) e.inv_hom_id
  map_add' x y := map_add e.hom.hom x y

def actualIso (n : ℕ) : TopCat.of (Squares n) ≅ TopCat.of (SF n) where
  hom := toSpace n
  inv := toSquares n
  hom_inv_id := rfl
  inv_hom_id := rfl

abbrev SquareH (n : ℕ) := (integral 1).obj (TopCat.of (Squares n))

def toValues {n : ℕ} (o : Origin n) (hn : Reading.Allowed n) :
    SquareH n ≃+ Values o :=
  additive ((integral 1).mapIso (actualIso n) ≪≫ spaceIso o hn)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0
def unbit (x : ZMod 2) : Bool := decide (x=1)
theorem bit_unbit : ∀ x, bit (unbit x)=x := by decide +kernel
theorem unbit_bit : ∀ b, unbit (bit b)=b := by decide +kernel
theorem bit_add : ∀ b c, bit (b ^^ c)=bit b+bit c := by decide +kernel

def coordinates12 (o : Origin 12) : Values o ≃+ (Strip.Pair → ℤ) :=
  let g := o.grid12.2.choose
  let inv := o.grid12.2.choose_spec
  { toFun := fun a => o.for12 a.elem
    invFun := fun v => ⟨g v⟩
    left_inv := fun x => Values.ext (inv.1 x.elem)
    right_inv := fun v => inv.2 v
    map_add' := fun a b => o.grid12.1 a.elem b.elem }

def coordinates13 (o : Origin 13) : Values o ≃+ ((Pair13 → ℤ) × ZMod 2) :=
  let g := o.grid13.2.choose
  let inv := o.grid13.2.choose_spec
  { toFun := fun a => ((o.for13 a.elem).1,bit (o.for13 a.elem).2)
    invFun := fun v => ⟨g (v.1,unbit v.2)⟩
    left_inv := by
      intro x
      apply Values.ext
      change g ((o.for13 x.elem).1,unbit (bit (o.for13 x.elem).2)) = x.elem
      rw [unbit_bit]
      exact inv.1 x.elem
    right_inv := by
      rintro ⟨v,b⟩
      change ((o.for13 (g (v,unbit b))).1,bit (o.for13 (g (v,unbit b))).2)=(v,b)
      rw [inv.2,bit_unbit]
    map_add' := by
      intro x y
      change ((o.for13 (x.elem*y.elem)).1,bit (o.for13 (x.elem*y.elem)).2) = _
      rw [o.grid13.1]
      exact Prod.ext rfl (bit_add _ _) }

def twelve (o : Origin 12) : SquareH 12 ≃+ (Strip.Pair → ℤ) :=
  (toValues o Cells.dozen).trans (coordinates12 o)

def thirteen (o : Origin 13) : SquareH 13 ≃+ ((Pair13 → ℤ) × ZMod 2) :=
  (toValues o Cells.extra).trans (coordinates13 o)

def enumerate {A : Type} {m : ℕ} (e : Exactly A m) : Fin m ≃ A :=
  let l := e.choose
  let h := e.choose_spec
  let g : Fin l.length ≃ A := Equiv.ofBijective l.get
    ⟨List.nodup_iff_injective_get.mp h.2.1,fun a => List.get_of_mem (h.2.2 a)⟩
  (finCongr h.1.symm).trans g

def reindex {A B : Type} (e : B ≃ A) : (A → ℤ) ≃+ (B → ℤ) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := funext fun i => congrArg f (e.apply_symm_apply i)
  right_inv f := funext fun i => congrArg f (e.symm_apply_apply i)
  map_add' _ _ := rfl

def H12 : SquareH 12 ≃+ (Fin 66 → ℤ) :=
  (twelve (Cells.vertex Cells.dozen)).trans (reindex (enumerate discrete_result.1))

def H13 : SquareH 13 ≃+ ((Fin 78 → ℤ) × ZMod 2) :=
  (thirteen (Cells.vertex Cells.extra)).trans
    ((reindex (enumerate discrete_result.2.1)).prodCongr (AddEquiv.refl _))

theorem integral_classification :
    Nonempty (SquareH 12 ≃+ (Fin 66 → ℤ)) ∧
    Nonempty (SquareH 13 ≃+ ((Fin 78 → ℤ) × ZMod 2)) :=
  ⟨⟨H12⟩,⟨H13⟩⟩

#print axioms H12
#print axioms H13
#print axioms integral_classification
end LabelledSquare.Classification
