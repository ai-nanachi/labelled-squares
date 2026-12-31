/- The coefficient group contributed by the binary summand. -/
import ChangeOfRing
import Mathlib.Data.ZMod.Basic
/- Keep the same instance search path as for Dimensions in both layouts. -/
import Mathlib.Algebra.Field.ZMod

noncomputable section
open scoped TensorProduct
namespace LabelledSquare.Coefficients

def twice (G : Type) [AddCommGroup G] : G →+ G :=
  AddMonoidHom.id G + AddMonoidHom.id G

abbrev ModTwo (G : Type) [AddCommGroup G] := G ⧸ (twice G).range

variable (G : Type) [AddCommGroup G]

def cutTwo : G →+ ModTwo G := QuotientAddGroup.mk' _
theorem cut_zero (a : G) : cutTwo G a = 0 ↔ ∃ b : G, b+b=a := by
  exact (QuotientAddGroup.eq_zero_iff _).trans AddMonoidHom.mem_range

theorem cut_add : cutTwo G + cutTwo G=0 := by
  apply AddMonoidHom.ext
  intro a
  change cutTwo G a + cutTwo G a=0
  rw [← map_add]
  exact (cut_zero G _).mpr ⟨a,rfl⟩

theorem binary (k : ZMod 2) : k=0 ∨ k=1 := by
  exact (by decide +kernel : ∀ a : ZMod 2, a=0 ∨ a=1) k

theorem one_one : (1:ZMod 2)+1=0 := by decide +kernel

def digit : ZMod 2 →+ G →+ ModTwo G :=
  AddMonoidHom.mk' (fun k => if k=0 then 0 else cutTwo G) (by
    intro a b
    rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
      simp [one_one,cut_add])

def atOne : G →+ (ZMod 2 ⊗[ℤ] G) := tensor 1

theorem contains : (twice G).range ≤ (atOne G).ker := by
  rintro _ ⟨b,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  change (1:ZMod 2) ⊗ₜ[ℤ] (b+b) = 0
  rw [TensorProduct.tmul_add,← TensorProduct.add_tmul,one_one,TensorProduct.zero_tmul]

def uncut : ModTwo G →+ (ZMod 2 ⊗[ℤ] G) :=
  QuotientAddGroup.lift _ (atOne G) (contains G)

theorem on_bit (a : G) : lift (digit G) ((1:ZMod 2) ⊗ₜ[ℤ] a)=cutTwo G a := by
  change digit G 1 a=cutTwo G a
  simp [digit]

theorem uncut_cut (a : G) : uncut G (cutTwo G a)=(1:ZMod 2) ⊗ₜ[ℤ] a := rfl

def reduce : (ZMod 2 ⊗[ℤ] G) ≃+ ModTwo G where
  toFun := lift (digit G)
  invFun := uncut G
  left_inv u := by
    induction u using TensorProduct.inductionOn with
    | tmul k a =>
      rcases binary k with rfl|rfl
      · rw [TensorProduct.zero_tmul,map_zero,map_zero]
      · rw [on_bit,uncut_cut]
    | add u v h k => rw [map_add,map_add,h,k]
  right_inv u := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (twice G).range u
    exact on_bit G a
  map_add' := map_add _

theorem reduce_one (a : G) : reduce G ((1:ZMod 2) ⊗ₜ[ℤ] a)=cutTwo G a := on_bit G a

theorem divisible (h : ∀ a : G, ∃ b, b+b=a) : Subsingleton (ModTwo G) := by
  have z (u : ModTwo G) : u=0 := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (twice G).range u
    exact (cut_zero G a).mpr (h a)
  exact ⟨fun u v => (z u).trans (z v).symm⟩

def exponent_two (h : ∀ a : G, a+a=0) : ModTwo G ≃+ G :=
  (AddEquiv.ofBijective (cutTwo G) ⟨by
    intro a b e
    have k : cutTwo G (a-b)=0 := by rw [map_sub,e,sub_self]
    obtain ⟨v,hv⟩ := (cut_zero G _).mp k
    exact sub_eq_zero.mp (hv.symm.trans (h v)),
    QuotientAddGroup.mk'_surjective _⟩).symm

#print axioms reduce
#print axioms divisible
#print axioms exponent_two

end LabelledSquare.Coefficients
