/- The splitting is equivariant over every abelian coefficient group.
   In particular no relabelling adds a function of the free coordinates
   to the last coordinate. -/
import Fields
import LabelAction

noncomputable section
open CategoryTheory
namespace LabelledSquare.AnyGroup
open Statement Classification Coefficients Rename
variable (G : Type) [AddCommGroup G]

def rem : X 13 G →+ ModTwo G :=
  (AddMonoidHom.snd (Fin 78 → G) (ModTwo G)).comp (source13 G).toAddMonoidHom

theorem rem_scalar (x : SquareH 13) (a : G) :
    rem G (weigh (TopCat.of (Squares 13)) (AddCommGrpCat.of G) x a) =
      reduce G (TensorProduct.tmul ℤ (H13 x).2 a) :=
  congrArg Prod.snd
    (mixed_pure (X:=TopCat.of (Squares 13)) (A:=AddCommGrpCat.of G) H13 x a)

theorem invariant (ρ : Equiv.Perm (Fin 13)) (x : X 13 G) :
    rem G ((homology G).map (squares ρ) x)=rem G x := by
  have h : (rem G).comp ((homology G).map (squares ρ)).hom=rem G := by
    apply ext_value (X:=TopCat.of (Squares 13)) (A:=AddCommGrpCat.of G)
      (D:=AddCommGrpCat.of (ModTwo G))
    intro z a
    change rem G (top (squares ρ) (AddCommGrpCat.of G)
      (weigh (TopCat.of (Squares 13)) (AddCommGrpCat.of G) z a))=_
    rw [weigh_nat]
    have e : (H13 (top (squares ρ) Singular.R z)).2=(H13 z).2 := invariant_bit z ρ
    erw [rem_scalar,rem_scalar,e]
  exact DFunLike.congr_fun h x

theorem equivariant (ρ : Equiv.Perm (Fin 13)) (x : X 13 G) :
    decompose13 G ((homology G).map (squares ρ) x) =
    ((homology G).map (points ρ) (decompose13 G x).1,(decompose13 G x).2) := by
  refine Prod.ext ?_ (invariant G ρ x)
  simp only [projection]
  have h := congrArg (homology G).map (Rename.natural ρ)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact congrArg (fun f : X 13 G ⟶ Y 13 G => f x) h

theorem lifted_fixed (ρ : Equiv.Perm (Fin 13)) (a : G) :
    (homology G).map (squares ρ) (marked G a)=marked G a := by
  apply (decompose13 G).injective
  rw [equivariant,mark_value]
  exact Prod.ext (map_zero ((homology G).map (points ρ)).hom) rfl

theorem kernel (x : X 13 G) :
    (homology G).map (takeCentres 13) x=0 ↔ ∃ a : G, x=marked G a := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (twice G).range (decompose13 G x).2
    refine ⟨a,(decompose13 G).injective ?_⟩
    rw [mark_value]
    exact Prod.ext ((projection G x).trans h) ha.symm
  · rintro ⟨a,rfl⟩
    rw [← projection,mark_value]

/-- Summary using the actual singular homology functor and centre map. -/
theorem full_result :
    IsIso ((homology G).map (takeCentres 12)) ∧
    Function.Surjective ((homology G).map (takeCentres 13)) ∧
    (IsIso ((homology G).map (takeCentres 13)) ↔ ∀ a : G, ∃ b : G, b+b=a) ∧
    ∃ e : X 13 G ≃+ (Y 13 G × ModTwo G),
      (∀ x, (e x).1=(homology G).map (takeCentres 13) x) ∧
      (∀ a : G, e (marked G a)=(0,cutTwo G a)) ∧
      (∀ ρ : Equiv.Perm (Fin 13), ∀ x, e ((homology G).map (squares ρ) x)=
        ((homology G).map (points ρ) (e x).1,(e x).2)) :=
  ⟨twelve_iso G,surjective13 G,thirteen_iso G,decompose13 G,projection G,mark_value G,equivariant G⟩

#print axioms equivariant
#print axioms lifted_fixed
#print axioms kernel
#print axioms full_result
end LabelledSquare.AnyGroup
