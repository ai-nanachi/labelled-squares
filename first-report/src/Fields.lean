/- Rational and two-element coefficients. The extra coordinate
   is placed at index 0 in the 79-entry array. -/
import EveryCoefficient

noncomputable section
open CategoryTheory
namespace LabelledSquare.AnyGroup
open Coefficients Statement

theorem isIso_of_bij {A B : AddCommGrpCat.{0}} (f : A ⟶ B) (h : Function.Bijective f) :
    IsIso f := by
  let e := AddEquiv.ofBijective f.hom h
  exact ⟨⟨AddCommGrpCat.ofHom e.symm.toAddMonoidHom,
    AddCommGrpCat.ext (fun x => e.symm_apply_apply x),
    AddCommGrpCat.ext (fun x => e.apply_symm_apply x)⟩⟩

theorem twelve_iso (G : Type) [AddCommGroup G] :
    IsIso ((homology G).map (takeCentres 12)) :=
  isIso_of_bij _ (bijective12 G)

theorem thirteen_iso (G : Type) [AddCommGroup G] :
    IsIso ((homology G).map (takeCentres 13)) ↔ ∀ a : G, ∃ b : G, b+b=a := by
  rw [← injective13_iff]
  constructor
  · intro _;exact AddCommGrpCat.injective_of_mono _
  · exact fun h => isIso_of_bij _ ⟨h,surjective13 _⟩

theorem half_field (K : Type) [Field K] (h : (2:K) ≠ 0) :
    IsIso ((homology K).map (takeCentres 13)) := by
  apply (thirteen_iso K).mpr
  intro a
  exact ⟨a / 2,by rw [← two_mul,mul_div_cancel₀ _ h]⟩

theorem rationals :
    IsIso ((homology ℚ).map (takeCentres 12)) ∧
    IsIso ((homology ℚ).map (takeCentres 13)) :=
  ⟨twelve_iso _,half_field _ (by norm_num)⟩

def extra {m : ℕ} (G : Type) [AddCommGroup G] :
    ((Fin m → G) × G) ≃+ (Fin (m+1) → G) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (m+1) => G))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem two_zero : ∀ a : ZMod 2, a+a=0 := by decide +kernel

def flat13 (G : Type) [AddCommGroup G] (h : ∀ a : G, a+a=0) :
    X 13 G ≃+ (Fin 79 → G) :=
  ((source13 G).trans ((AddEquiv.refl _).prodCongr (exponent_two G h))).trans (extra G)

theorem drop (G : Type) [AddCommGroup G] (h : ∀ a : G, a+a=0)
    (x : X 13 G) (i : Fin 78) :
    target13 G ((homology G).map (takeCentres 13) x) i=flat13 G h x i.succ := by
  rw [commute13]
  rfl

theorem head (G : Type) [AddCommGroup G] (h : ∀ a : G, a+a=0) (a : G) :
    flat13 G h (marked G a) 0=a := by
  unfold flat13
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,mark_coordinates]
  exact (exponent_two G h).apply_symm_apply a

theorem characteristic_two :
    IsIso ((homology (ZMod 2)).map (takeCentres 12)) ∧
    ¬ Function.Injective ((homology (ZMod 2)).map (takeCentres 13)) ∧
    (∃ e : X 13 (ZMod 2) ≃+ (Fin 79 → ZMod 2),
      (∀ x i, target13 (ZMod 2) ((homology (ZMod 2)).map (takeCentres 13) x) i=e x i.succ) ∧
      e (marked (ZMod 2) 1) 0=1) := by
  refine ⟨twelve_iso _,?_,flat13 (ZMod 2) two_zero,drop _ _,head _ _ _⟩
  rw [injective13_iff]
  intro h
  obtain ⟨b,hb⟩ := h 1
  exact one_ne_zero (hb.symm.trans (two_zero b))

#print axioms thirteen_iso
#print axioms half_field
#print axioms rationals
#print axioms characteristic_two
end LabelledSquare.AnyGroup
