/- Subtract access paths at the boundary and read the resulting
   cycle. This gives a natural retraction for coefficient changes. -/
import Access

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial unitInterval
namespace LabelledSquare.Coefficients
open Singular
open HomologicalComplex
variable {X Y : TopCat.{0}} {A B D : AddCommGrpCat.{0}}

def adjust (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).X 1 ⟶ (Ch X A).X 1 :=
  𝟙 _ - (Ch X A).d 1 0 ≫ access X A

theorem closed (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    adjust X A ≫ (Ch X A).d 1 0=0 := by
  rw [adjust,Preadditive.sub_comp,Category.id_comp,Category.assoc,cut,sub_self]

theorem on_cycles (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).iCycles 1 ≫ adjust X A=(Ch X A).iCycles 1 := by
  rw [adjust,Preadditive.comp_sub,Category.comp_id,← Category.assoc,
    iCycles_d,Limits.zero_comp,sub_zero]

theorem adjusted (X : TopCat.{0}) (a : A) :
    (put X a).f 1 ≫ adjust X A=adjust X R ≫ (put X a).f 1 := by
  rw [adjust,adjust,Preadditive.comp_sub,Preadditive.sub_comp,Category.comp_id,
    Category.id_comp,(put X a).comm_assoc,commute,Category.assoc]

def read (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : (Ch X A).X 1 ⟶ H₁ X A :=
  (Ch X A).liftCycles (adjust X A) 0 (by simp) (closed X A) ≫ (Ch X A).homologyπ 1

@[reassoc] theorem representative (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    read X A ≫ (Ch X A).homologyι 1=adjust X A ≫ (Ch X A).pOpcycles 1 := by
  rw [read,Category.assoc,homology_π_ι,liftCycles_i_assoc]

@[reassoc] theorem unchanged (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).iCycles 1 ≫ read X A=(Ch X A).homologyπ 1 := by
  apply (cancel_mono ((Ch X A).homologyι 1)).mp
  rw [Category.assoc,representative,← Category.assoc,on_cycles,homology_π_ι]

@[reassoc] theorem kills (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    (Ch X A).d 2 1 ≫ read X A=0 := by
  apply (cancel_mono ((Ch X A).homologyι 1)).mp
  rw [Category.assoc,representative,← Category.assoc,adjust,Preadditive.comp_sub,
    Category.comp_id,← Category.assoc,d_comp_d,Limits.zero_comp,sub_zero,d_pOpcycles,Limits.zero_comp]

theorem read_natural (X : TopCat.{0}) (a : A) :
    (put X a).f 1 ≫ read X A=read X R ≫ unitMap X a := by
  apply (cancel_mono ((Ch X A).homologyι 1)).mp
  rw [Category.assoc,representative,← Category.assoc,adjusted,Category.assoc,
    Category.assoc (read X R),unitMap,homologyι_naturality,
    representative_assoc,p_opcyclesMap]

theorem read_epi {f g : H₁ X A ⟶ D} (h : read X A ≫ f=read X A ≫ g) : f=g := by
  apply (cancel_epi ((Ch X A).homologyπ 1)).mp
  rw [← unchanged,Category.assoc,Category.assoc,h]

/-- Scalars times integral classes jointly generate first homology.
    Neither path connectedness nor freeness of the coefficients is assumed. -/
theorem ext_H {f g : H₁ X A ⟶ D}
    (h : ∀ a : A, unitMap X a ≫ f=unitMap X a ≫ g) : f=g := by
  apply read_epi
  apply by_scalars
  intro a
  rw [← Category.assoc,← Category.assoc,read_natural,Category.assoc,Category.assoc,h]

#print axioms read_natural
#print axioms ext_H

end LabelledSquare.Coefficients
