/- Actual vector space dimensions and the linear centre map. -/
import ScalarAction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LabelledSquare.FieldCase
open Coefficients Statement Classification AnyGroup
variable (k : Type) [Field k] {T : TopCat.{0}} {m : ℕ}

def basis (f : H₁ T Singular.R ≃+ (Fin m → ℤ)) :
    V k T ≃ₗ[k] (Fin m → k) :=
  (free (AddCommGrpCat.of k) f).toLinearEquiv (by
    refine lift_linear (free (AddCommGrpCat.of k) f).toAddMonoidHom ?_
    intro x c a
    change free (AddCommGrpCat.of k) f (single T k x (c*a)) =
      c • free (AddCommGrpCat.of k) f (single T k x a)
    rw [single,free_pure,free_pure]
    funext i
    exact smul_comm (f x i) c a)

def linear12 : V k (TopCat.of (Squares 12)) ≃ₗ[k] V k (TopCat.of (Points 12)) :=
  LinearEquiv.ofBijective (induced k (takeCentres 12)) (bijective12 k)

def odd13 (h : (2:k)≠0) :
    V k (TopCat.of (Squares 13)) ≃ₗ[k] V k (TopCat.of (Points 13)) :=
  LinearEquiv.ofBijective (induced k (takeCentres 13))
    ⟨(injective13_iff k).mpr (fun a => ⟨a/2,by rw [← two_mul,mul_div_cancel₀ _ h]⟩),
      surjective13 k⟩

theorem char2 (h : (2:k)=0) (x : k) : x+x=0 := by rw [← two_mul,h,zero_mul]

abbrev S (n : ℕ) := TopCat.of (Squares n)
abbrev P (n : ℕ) := TopCat.of (Points n)

def charBasis (h : (2:k)=0) : V k (S 13) ≃+ (Fin 79 → k) :=
  flat13 k (char2 k h)

theorem pure13 (h : (2:k)=0) (z : H₁ (S 13) Singular.R) (a : k) :
    charBasis k h (single (S 13) k z a) =
    extra k ((fun i => (H13 z).1 i • a),if (H13 z).2=0 then 0 else a) := by
  have e : source13 k (single (S 13) k z a)=
      (fun i => (H13 z).1 i • a,reduce k ((H13 z).2 ⊗ₜ[ℤ] a)) :=
    mixed_pure (X:=S 13) (A:=AddCommGrpCat.of k) H13 z a
  erw [charBasis,flat13,AddEquiv.trans_apply,AddEquiv.trans_apply,e]
  apply congrArg (extra k)
  refine Prod.ext rfl ?_
  change exponent_two k (char2 k h) (reduce k ((H13 z).2 ⊗ₜ[ℤ] a)) = if (H13 z).2=0 then 0 else a
  rcases binary (H13 z).2 with d|d
  · rw [d,TensorProduct.zero_tmul,map_zero,map_zero,ite_eq_left rfl]
  · rw [d,reduce_one,ite_eq_right one_ne_zero]
    exact (exponent_two k (char2 k h)).apply_symm_apply a

def even13 (h : (2:k)=0) : V k (S 13) ≃ₗ[k] (Fin 79 → k) :=
  (charBasis k h).toLinearEquiv (by
    refine lift_linear (T:=S 13) (charBasis k h).toAddMonoidHom ?_
    intro z c a
    change charBasis k h (single (S 13) k z (c*a)) =
      c • charBasis k h (single (S 13) k z a)
    rw [pure13 k h,pure13 k h]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (if (H13 z).2=0 then 0 else c*a)=c*(if (H13 z).2=0 then 0 else a)
      split <;> simp
    · exact smul_comm ((H13 z).1 j) c a)

theorem loses_one (h : (2:k)=0) (z : V k (S 13)) (i : Fin 78) :
    basis k (T:=P 13) plane13 (induced k (takeCentres 13) z) i=even13 k h z i.succ :=
  drop k (char2 k h) z i

theorem dimension {T : TopCat.{0}} (e : V k T ≃ₗ[k] (Fin m → k)) :
    Module.finrank k (V k T)=m := by rw [e.finrank_eq,Module.finrank_pi,Fintype.card_fin]

open scoped Classical in
theorem dimensions :
    Module.finrank k (V k (S 12))=66 ∧ Module.finrank k (V k (P 12))=66 ∧
    Module.finrank k (V k (S 13))=(if (2:k)=0 then 79 else 78) ∧
    Module.finrank k (V k (P 13))=78 := by
  let a := basis k (T:=P 13) plane13
  refine ⟨dimension k (basis k (T:=S 12) H12),dimension k (basis k (T:=P 12) plane12),?_,
    dimension k a⟩
  split
  · rename_i h;exact dimension k (even13 k h)
  · rename_i h;exact dimension k ((odd13 k h).trans a)

theorem two_field :
    Module.finrank (ZMod 2) (V (ZMod 2) (S 12))=66 ∧
    Module.finrank (ZMod 2) (V (ZMod 2) (S 13))=79 := by
  have d := dimensions (ZMod 2)
  exact ⟨d.1,d.2.2.1.trans (ite_eq_left (show (2:ZMod 2)=0 by decide +kernel))⟩

#print axioms pure13
#print axioms loses_one
#print axioms dimensions
#print axioms two_field
end LabelledSquare.FieldCase
