/- Close the other composite on all singular chains, using a
   correction on vertices. No generation theorem for loops and no
   presupposed comparison of cellular and singular homology is used. -/
import Potential

noncomputable section
open CategoryTheory
open scoped unitInterval Simplicial
namespace LabelledSquare.Realize
open Reading Singular LabelledSquare.Dyadic
variable {n : ℕ} (o : FourByFour.Compression.Origin n) (hn : Allowed n)

theorem any_path (p : C(I,DF n)) :
    Chain.val p=raw o (total (via o hn) p)+potential o (p 1)-potential o (p 0) := by
  obtain ⟨m,g⟩ := can_sample p.continuous
  rw [compute (law o hn) g]
  induction m generalizing p with
  | zero =>
    exact short_value o hn (p:=p) (fun t => g _ _ (by simpa only [pow_zero] using diameter 0 t))
  | succ m ih =>
    have a := ih (p.comp Chain.early) (g.half dist_l)
    have b := ih (p.comp Chain.late) (g.half dist_r)
    rw [Chain.halves,a,b,sample,raw_add]
    change raw o (sample (via o hn) (p ∘ l) m)+potential o (p (l 1))-potential o (p (l 0))+
        (raw o (sample (via o hn) (p ∘ r) m)+potential o (p (r 1))-potential o (p (r 0))) = _
    rw [left,right,middle]
    abel

def atVertices : (K (gr n)).X 0 ⟶ (K (gr n)).opcycles 1 :=
  Limits.Sigma.desc (f:=fun _ : sx (DF n) _⦋0⦌ => R)
    (fun v => potential o (TopCat.toSSetObj₀Equiv v))

theorem boundary_value (x : DF n) :
    vertex (X:=gr n) x ≫ atVertices o = potential o x := by
  have f : ∀ v : sx (DF n) _⦋0⦌, (sx (DF n)).ιChainComplex v ≫ atVertices o =
      potential o (TopCat.toSSetObj₀Equiv v) :=
    fun v => Limits.Sigma.ι_comp_desc (f:=fun _ : sx (DF n) _⦋0⦌ => R)
      (fun p => potential o (TopCat.toSSetObj₀Equiv p)) v
  unfold vertex
  rw [f,Equiv.apply_symm_apply]

def backToChains : AddCommGrpCat.of (Values o) ⟶ (K (gr n)).opcycles 1 :=
  toGrid o ≫ (K (gr n)).homologyι 1

theorem on_segment (p : C(I,DF n)) :
    Singular.segment (X:=gr n) p ≫ (K (gr n)).pOpcycles 1 =
    Singular.segment (X:=gr n) p ≫
      (cochain (via o hn) ≫ backToChains o + (K (gr n)).d 1 0 ≫ atVertices o) := by
  rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,boundary,
    Preadditive.sub_comp,boundary_value,boundary_value]
  have h : Singular.segment (X:=gr n) p ≫ cochain (via o hn) =
      evalOne (total (via o hn) p) :=
    (on_cell _ _).trans (congrArg (fun w => evalOne (total (via o hn) w)) (curve_segment p))
  rw [h,backToChains,toGrid_raw,← add_sub_assoc]
  exact any_path o hn p

theorem coboundary :
    (K (gr n)).pOpcycles 1 =
    cochain (via o hn) ≫ backToChains o + (K (gr n)).d 1 0 ≫ atVertices o := by
  apply SSet.chainComplex_hom_ext
  intro c
  let p : C(I,DF n) :=
    ((gr n).toSSetObjEquiv _ c).comp
      ⟨Convexity.StdSimplex.homeomorphI.symm,Convexity.StdSimplex.homeomorphI.symm.continuous⟩
  have e : simplex (X:=gr n) p=c := by
    apply ((gr n).toSSetObjEquiv _).injective
    apply ContinuousMap.ext;intro t
    rw [simplex,Equiv.apply_symm_apply]
    change ((gr n).toSSetObjEquiv _ c)
      (Convexity.StdSimplex.homeomorphI.symm (Convexity.StdSimplex.homeomorphI t)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← e]
  exact on_segment o hn p

theorem cycle_comparison :
    (K (gr n)).iCycles 1 ≫ (K (gr n)).pOpcycles 1 =
      (K (gr n)).iCycles 1 ≫ cochain (via o hn) ≫ backToChains o := by
  rw [coboundary o hn,Preadditive.comp_add,← Category.assoc _ ((K (gr n)).d 1 0),
    HomologicalComplex.iCycles_d,Limits.zero_comp,add_zero]

theorem right_inverse :
    readGrid o hn ≫ toGrid o = 𝟙 _ := by
  let L := K (gr n)
  apply (cancel_mono (L.homologyι 1)).mp
  apply (cancel_epi (L.homologyπ 1)).mp
  let g : AddCommGrpCat.of (Values o) ⟶ L.homology 1 := toGrid o
  change L.homologyπ 1 ≫ ((L.homologyι 1 ≫
    L.descOpcycles (cochain (via o hn)) 2 (by simp) (cocycle (law o hn))) ≫ g) ≫
    L.homologyι 1 = L.homologyπ 1 ≫ (𝟙 (L.homology 1)) ≫ L.homologyι 1
  simp only [Category.id_comp,Category.assoc,HomologicalComplex.homology_π_ι,
    HomologicalComplex.homology_π_ι_assoc,HomologicalComplex.p_descOpcycles_assoc]
  exact (cycle_comparison o hn).symm

def gridIso : HomGrid n ≅ AddCommGrpCat.of (Values o) where
  hom := readGrid o hn
  inv := toGrid o
  hom_inv_id := right_inverse o hn
  inv_hom_id := left_inverse o hn

def spaceIso :
    (integral 1).obj (TopCat.of (SF n)) ≅ AddCommGrpCat.of (Values o) :=
  (homologyIso n 1).symm ≪≫ gridIso o hn

#print axioms right_inverse
#print axioms spaceIso
end LabelledSquare.Realize
