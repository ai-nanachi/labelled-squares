/- Completeness of the winding coordinates on the target. -/
import Recover
import MeridianBound

noncomputable section
open CategoryTheory
namespace LabelledSquare.Projection
open FourByFour FourByFour.Compression
open Statement Classification Reading Crossing

variable {n : ℕ} {i j : Fin n}

def sense (e : i≠j) : ModBoundaries n →+ ℤ :=
  (Character.onQuotient (difference e).additive).hom

def total12 (o : Origin 12) : ModBoundaries 12 →+ (Strip.Pair → ℤ) :=
  AddMonoidHom.mk' (fun a k => sense (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (sense (distinct o k.lo k.lt k.hi)) x y)

def total13 (o : Origin 13) : ModBoundaries 13 →+ (Pair13 → ℤ) :=
  AddMonoidHom.mk' (fun a k => sense (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (sense (distinct o k.lo k.lt k.hi)) x y)

def m12 (k : Strip.Pair) : ModBoundaries 12 :=
  meridian (n:=12) ⟨k.i-1,by have := k.lt;have := k.hi;omega⟩
    ⟨k.j-1,by have := k.hi;omega⟩ (1:ℤ)
def m13 (k : Pair13) : ModBoundaries 13 :=
  meridian (n:=13) ⟨k.i-1,by have := k.lt;have := k.hi;omega⟩
    ⟨k.j-1,by have := k.hi;omega⟩ (1:ℤ)

theorem inject12 (o : Origin 12) : Function.Injective (read12 o) := by
  let := Fintype.ofEquiv (Fin 66) (enumerate discrete_result.1)
  refine Crossing.complete m12 ?_ (read12 o) (total12 o) (fun _ => rfl) (onto12 o)
  intro a b l
  exact ⟨⟨a.val+1,b.val+1,by omega,by omega,by omega⟩,rfl⟩

theorem inject13 (o : Origin 13) : Function.Injective (read13 o) := by
  let := Fintype.ofEquiv (Fin 78) (enumerate discrete_result.2.1)
  refine Crossing.complete m13 ?_ (read13 o) (total13 o) (fun _ => rfl) (onto13 o)
  intro a b l
  exact ⟨⟨a.val+1,b.val+1,by omega,by omega,by omega⟩,rfl⟩

def target12 (o : Origin 12) : PointH 12 ≃+ (Strip.Pair → ℤ) :=
  AddEquiv.ofBijective (read12 o) ⟨inject12 o,onto12 o⟩
def target13 (o : Origin 13) : PointH 13 ≃+ (Pair13 → ℤ) :=
  AddEquiv.ofBijective (read13 o) ⟨inject13 o,onto13 o⟩

theorem full12 : Function.Surjective (centreH 12) := by
  let o := Cells.vertex Cells.dozen
  intro y
  refine ⟨(twelve o).symm (read12 o y),inject12 o ?_⟩
  rw [recover12,AddEquiv.apply_symm_apply]

theorem full13 : Function.Surjective (centreH 13) := by
  let o := Cells.vertex Cells.extra
  intro y
  refine ⟨(thirteen o).symm (read13 o y,0),inject13 o ?_⟩
  rw [recover13,AddEquiv.apply_symm_apply]

#print axioms inject12
#print axioms inject13
#print axioms full12
#print axioms full13
end LabelledSquare.Projection
