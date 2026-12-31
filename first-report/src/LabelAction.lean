/- All pair coordinates transform by the underlying permutation.
   The order-two projection for thirteen labels has no additive
   correction from the free coordinates. -/
import InvariantBit

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Rename
open FourByFour FourByFour.Compression
open Statement Projection Classification Reading Realize Singular
open LabelledSquare.Motion
variable {n : ℕ} {w : List Move} {i j : Fin n}


variable (o : Origin n) (hn : Allowed n)
open FourByFour.Census

include hn in
theorem twoWays (e : play o.home w=some o.home) (ne : i≠j) :
    turns (seats o.home o.size i) (seats o.home o.size j) w =
    turns (seats o.home o.size j) (seats o.home o.size i) w := by
  have b := onBoard o.good o.size
  have c := FourByFour.Motion.pure_path hn o.good o.size e
  have d := FourByFour.Motion.winding hn o.good o.size e (b.mem i) (b.mem j) (b.inj.ne ne)
  have f := FourByFour.Motion.winding hn o.good o.size e (b.mem j) (b.mem i) (b.inj.ne ne.symm)
  rw [FourByFour.Book.value _ c] at d f
  apply neg_injective
  rw [← d,← f]
  exact FourByFour.Book.twoOrders (book n) (decode n) (FourByFour.Motion.model hn) c _ _

include o hn in
theorem symmetry (x : SquareH n) (h : i≠j) :
    winding h (centreH n x)=winding h.symm (centreH n x) := by
  obtain ⟨w,e,rfl⟩ := rep o hn x
  rw [winding_loop,winding_loop]
  exact twoWays o hn e h

include o hn in
theorem natural_winding (x : SquareH n) (ρ : Equiv.Perm (Fin n)) (h : i≠j) :
    winding h (centreH n (onX ρ x))=winding (ρ.injective.ne h) (centreH n x) := by
  obtain ⟨w,e,rfl⟩ := rep o hn x
  have t : onX ρ (liftClass o e (1:ℤ))=liftClass (rotated ρ o) (closes ρ o e) (1:ℤ) :=
    congrArg (fun f : R ⟶ SquareH n => f (1:ℤ)) (with_squares ρ o e)
  rw [t,winding_loop,winding_loop,row_seats]
  rfl

theorem invariant_bit (x : SquareH 13) (ρ : Equiv.Perm (Fin 13)) :
    (split13 (onX ρ x)).2=(split13 x).2 :=
  no_shear (Cells.vertex Cells.extra) ρ x

theorem fixed_class (ρ : Equiv.Perm (Fin 13)) :
    onX ρ (obstruction (1:ℤ))=obstruction (1:ℤ) := by
  apply split13.injective
  refine Prod.ext ?_ (invariant_bit _ _)
  have h : centreH 13 (obstruction (1:ℤ))=0 :=
    congrArg (fun f : Singular.R ⟶ PointH 13 => f (1:ℤ)) vanishes
  rw [first13,first13]
  change centreH 13 (onX ρ (obstruction (1:ℤ)))=centreH 13 (obstruction (1:ℤ))
  rw [interchange,h,map_zero]

theorem point_action (hn : Allowed n) (ρ : Equiv.Perm (Fin n)) (y : PointH n) (e : i≠j) :
    winding e (onY ρ y)=winding (ρ.injective.ne e) y ∧ winding e y=winding e.symm y := by
  have s : Function.Surjective (centreH n) := by
    rcases hn with rfl|rfl
    · exact full12
    · exact full13
  obtain ⟨x,rfl⟩ := s y
  rw [← interchange]
  exact ⟨natural_winding (Cells.vertex hn) hn _ _ _,symmetry (Cells.vertex hn) hn _ _⟩

theorem equivariance :
    (∀ n : ℕ, Allowed n → ∀ ρ : Equiv.Perm (Fin n), ∀ x : SquareH n, ∀ i j : Fin n, ∀ e : i≠j,
      winding e (centreH n (onX ρ x)) = winding (ρ.injective.ne e) (centreH n x)) ∧
    (∀ ρ : Equiv.Perm (Fin 13), ∀ x : SquareH 13, (split13 (onX ρ x)).2=(split13 x).2) ∧
    (∀ ρ : Equiv.Perm (Fin 13), onX ρ (obstruction (1:ℤ))=obstruction (1:ℤ)) :=
  ⟨fun _ h ρ x _ _ e => natural_winding (Cells.vertex h) h x ρ e,
    fun ρ x => invariant_bit x ρ,fixed_class⟩

#print axioms symmetry
#print axioms natural_winding
#print axioms invariant_bit
#print axioms fixed_class
#print axioms point_action
#print axioms equivariance

end LabelledSquare.Rename
