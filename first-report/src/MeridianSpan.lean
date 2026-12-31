/- Passing from arcs to all integral singular cycles. A quotient
   killing every meridian vanishes on the image of homology. -/
import LocalPrimitive

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval Simplicial
namespace LabelledSquare.Crossing
open Statement Singular

abbrev space (n : ℕ) := TopCat.of (Points n)
abbrev ModBoundaries (n : ℕ) := (K (space n)).opcycles 1
abbrev Homology (n : ℕ) := (K (space n)).homology 1
abbrev embed (n : ℕ) : Homology n ⟶ ModBoundaries n := (K (space n)).homologyι 1

variable {n : ℕ} {A : AddCommGrpCat.{0}}

def post (χ : ModBoundaries n ⟶ A) : Group n →+ (R ⟶ A) :=
  AddMonoidHom.mk' (fun f => f ≫ χ) (fun _ _ => Preadditive.add_comp ..)

def origins (n : ℕ) : (K (space n)).X 0 ⟶ ModBoundaries n :=
  Limits.Sigma.desc (f:=fun _ : sx (Points n) _⦋0⦌ => R)
    (fun v => lead (TopCat.toSSetObj₀Equiv v))

theorem boundary_origin (x : Points n) :
    vertex (X:=space n) x ≫ origins n=lead x := by
  have f : ∀ v : sx (Points n) _⦋0⦌, (sx (Points n)).ιChainComplex v ≫ origins n =
      lead (TopCat.toSSetObj₀Equiv v) :=
    fun v => Limits.Sigma.ι_comp_desc (f:=fun _ : sx (Points n) _⦋0⦌ => R)
      (fun p => lead (TopCat.toSSetObj₀Equiv p)) v
  unfold vertex
  rw [f,Equiv.apply_symm_apply]

variable {χ : ModBoundaries n ⟶ A}
theorem factors (h : annihilates (post χ)) :
    (K (space n)).pOpcycles 1 ≫ χ = (K (space n)).d 1 0 ≫ origins n ≫ χ := by
  apply SSet.chainComplex_hom_ext
  intro c
  let p : C(I,Points n) :=
    ((space n).toSSetObjEquiv _ c).comp
      ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩
  have e : simplex (X:=space n) p=c := by
    apply ((space n).toSSetObjEquiv _).injective
    apply ContinuousMap.ext;intro t
    rw [simplex,Equiv.apply_symm_apply]
    change ((space n).toSSetObjEquiv _ c)
      (Convexity.StdSimplex.homeomorphI.symm (Convexity.StdSimplex.homeomorphI t)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← e]
  change Singular.segment (X:=space n) p ≫ (K (space n)).pOpcycles 1 ≫ χ =
    Singular.segment (X:=space n) p ≫ (K (space n)).d 1 0 ≫ origins n ≫ χ
  rw [← Category.assoc,← Category.assoc,boundary,Preadditive.sub_comp,
    ← Category.assoc,← Category.assoc _ (origins n),boundary_origin,boundary_origin]
  exact primitive h p

theorem annihilate_H (h : annihilates (post χ)) : embed n ≫ χ=0 := by
  apply (cancel_epi ((K (space n)).homologyπ 1)).mp
  rw [embed,HomologicalComplex.homology_π_ι_assoc,factors h,
    ← Category.assoc,HomologicalComplex.iCycles_d,Limits.zero_comp,Limits.comp_zero]

theorem on_one {g : R ⟶ A} (h : g (1:ℤ)=0) : g=0 := by
  apply AddCommGrpCat.ext
  intro k
  change g.hom (k:ℤ)=0
  change g.hom (1:ℤ)=0 at h
  have w := map_zsmul g.hom (k:ℤ) (1:R)
  rw [h,smul_zero] at w
  have z : (k:ℤ) • (1:R) = k := by
    change (k:ℤ) • (1:ℤ) = (k:ℤ)
    simp
  rw [z] at w
  exact w

theorem span (W : AddSubgroup (ModBoundaries n))
    (h : ∀ i j : Fin n, i<j → meridian i j (1:ℤ) ∈ W) (x : Homology n) :
    embed n x ∈ W := by
  let χ : ModBoundaries n ⟶ AddCommGrpCat.of ((ModBoundaries n) ⧸ W) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' W)
  have z : annihilates (post χ) := by
    intro i j l
    apply on_one
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h i j l)
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact congrArg (fun f : Homology n ⟶ AddCommGrpCat.of ((ModBoundaries n) ⧸ W) => f x)
    (annihilate_H z)

#print axioms span

end LabelledSquare.Crossing
