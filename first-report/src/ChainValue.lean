/- Singular 1-chains modulo boundaries. We work before imposing
   the cycle equation, so endpoints can be kept through subdivisions. -/
import SingularValue

noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped unitInterval Simplicial
namespace LabelledSquare.Chain
open Singular
abbrev Target (X : Type) [TopologicalSpace X] := R ⟶ (K (TopCat.of X)).opcycles 1

variable {X : Type} [TopologicalSpace X]

def val (p : C(I,X)) : Target X :=
  segment (X:=TopCat.of X) p ≫ (K (TopCat.of X)).pOpcycles 1

def edgeMap (c : C(Δ₂,X)) (i : Fin 3) : C(I,X) where
  toFun t := c (edge i t)
  continuous_toFun :=
    c.continuous.comp ((StdSimplex.continuous_map (R:=ℝ) i.succAbove).comp
      StdSimplex.homeomorphI.symm.continuous)

theorem faced (c : C(Δ₂,X)) (i : Fin 3) :
    simplex (X:=TopCat.of X) (edgeMap c i) =
      (sx X).δ i (((TopCat.of X).toSSetObjEquiv _).symm c) := by
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  apply ContinuousMap.ext;intro u
  rw [TopCat.toSSetObjEquiv_δ_apply,simplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change c (StdSimplex.map i.succAbove
    (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI u))) = _
  rw [Homeomorph.symm_apply_apply]

theorem triangle (c : C(Δ₂,X)) :
    val (edgeMap c 2) + val (edgeMap c 0) = val (edgeMap c 1) := by
  let Y := TopCat.of X
  have h := (K Y).d_pOpcycles 2 1
  have a := congrArg (fun k : (K Y).X 2 ⟶ (K Y).opcycles 1 =>
    (ss Y).ιChainComplex (R:=R) ((Y.toSSetObjEquiv _).symm c) ≫ k) h
  dsimp only at a
  rw [← Category.assoc,SSet.ιChainComplex_d (n:=1),Fin.sum_univ_three] at a
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,Limits.comp_zero] at a
  norm_num at a
  unfold val Singular.segment
  rw [faced,faced,faced]
  apply sub_eq_zero.mp
  convert a using 1
  abel

theorem constant (x : X) : val (ContinuousMap.const _ x)=0 := by
  have a := triangle (ContinuousMap.const _ x)
  change val (ContinuousMap.const _ x)+val (ContinuousMap.const _ x) =
    val (ContinuousMap.const _ x) at a
  exact add_left_cancel (show val (ContinuousMap.const _ x)+val (ContinuousMap.const _ x) =
    val (ContinuousMap.const _ x)+0 by rw [add_zero];exact a)

def coord (k : Fin 3) (u : Δ₂) : I :=
  ⟨u.weights k,StdSimplex.weights_nonneg _,StdSimplex.weights_apply_le_one _ _⟩

theorem continuous_coord (k : Fin 3) : Continuous (coord k) :=
  (StdSimplex.continuous_weights_apply ℝ k).subtype_mk _

def lsup (u : Δ₂) : I := unitInterval.symm (coord 0 u)
def linf (u : Δ₂) : I := coord 2 u

theorem upper_cont : Continuous lsup :=
  unitInterval.continuous_symm.comp (continuous_coord _)
theorem lower_cont : Continuous linf := continuous_coord _

theorem weights (i : Fin 3) (t : I) (k : Fin 3) :
    (coord k (edge i t):ℝ) =
      (if i.succAbove 0 = k then 1-(t:ℝ) else 0) +
      (if i.succAbove 1 = k then (t:ℝ) else 0) := by
  change (edge i t).weights k=_
  rw [edge_eq,along_points,StdSimplex.weights_duple]
  simp [Finsupp.single_apply]
  split <;> simp

theorem e0 (t : I) : lsup (edge 0 t)=1 ∧ linf (edge 0 t)=t := by
  constructor <;> apply Subtype.ext <;> simp [lsup,linf,weights,Fin.succAbove]
theorem e1 (t : I) : lsup (edge 1 t)=t ∧ linf (edge 1 t)=t := by
  constructor <;> apply Subtype.ext <;> simp [lsup,linf,weights,Fin.succAbove]
theorem e2 (t : I) : lsup (edge 2 t)=t ∧ linf (edge 2 t)=0 := by
  constructor <;> apply Subtype.ext <;> simp [lsup,linf,weights,Fin.succAbove]


/-- Stokes' formula with the two triangles sharing the same diagonal. -/
theorem square (F : C(I × I,X)) :
    val ⟨fun t => F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ +
    val ⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
    val ⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ +
    val ⟨fun t => F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
  let d : C(I,X) := ⟨fun t => F (t,t),F.continuous.comp (continuous_id.prodMk continuous_id)⟩
  let lo : C(Δ₂,X) :=
    ⟨fun u => F (lsup u,linf u),F.continuous.comp (upper_cont.prodMk lower_cont)⟩
  let hi : C(Δ₂,X) :=
    ⟨fun u => F (linf u,lsup u),F.continuous.comp (lower_cont.prodMk upper_cont)⟩
  have l := triangle lo
  have h := triangle hi
  have g : edgeMap lo 1 = d := ContinuousMap.ext fun t => by
    change F (lsup (edge 1 t),linf (edge 1 t)) = F (t,t)
    rw [(e1 t).1,(e1 t).2]
  have v : edgeMap hi 1 = d := ContinuousMap.ext fun t => by
    change F (linf (edge 1 t),lsup (edge 1 t)) = F (t,t)
    rw [(e1 t).1,(e1 t).2]
  rw [g] at l;rw [v] at h
  refine Eq.trans ?_ (Eq.trans (l.trans h.symm) ?_)
  · apply congrArg₂ (·+·) <;> apply congrArg val <;> apply ContinuousMap.ext <;> intro t
    · change F (t,0) = F (lsup (edge 2 t),linf (edge 2 t))
      rw [(e2 t).1,(e2 t).2]
    · change F (1,t) = F (lsup (edge 0 t),linf (edge 0 t))
      rw [(e0 t).1,(e0 t).2]
  · apply congrArg₂ (·+·) <;> apply congrArg val <;> apply ContinuousMap.ext <;> intro t
    · change F (linf (edge 2 t),lsup (edge 2 t)) = F (0,t)
      rw [(e2 t).1,(e2 t).2]
    · change F (linf (edge 0 t),lsup (edge 0 t)) = F (t,1)
      rw [(e0 t).1,(e0 t).2]

def halve (s t : I) : I := ⟨((s:ℝ)+t)/2,by
  constructor <;> linarith [s.property.1,s.property.2,t.property.1,t.property.2]⟩
def early : C(I,I) := ⟨Dyadic.l,by unfold Dyadic.l;fun_prop⟩
def late : C(I,I) := ⟨Dyadic.r,by unfold Dyadic.r;fun_prop⟩

theorem halves (p : C(I,X)) :
    val p = val (p.comp early) + val (p.comp late) := by
  let h : C(Δ₂,I) := ⟨fun t => halve (lsup t) (linf t),by
    unfold halve
    exact Continuous.subtype_mk
      (((continuous_subtypeVal.comp upper_cont).add
        (continuous_subtypeVal.comp lower_cont)).div_const _) _⟩
  have e : edgeMap (p.comp h) 1 = p := ContinuousMap.ext fun t => by
    change p (halve (lsup (edge 1 t)) (linf (edge 1 t)))=p t
    rw [(e1 t).1,(e1 t).2]
    apply congrArg p; apply Subtype.ext;change ((t:ℝ)+t)/2=t;ring
  have a : edgeMap (p.comp h) 2 = p.comp early := ContinuousMap.ext fun t => by
    change p (halve (lsup (edge 2 t)) (linf (edge 2 t)))=p (Dyadic.l t)
    rw [(e2 t).1,(e2 t).2]
    apply congrArg p;apply Subtype.ext;change ((t:ℝ)+0)/2=(t:ℝ)/2;ring
  have b : edgeMap (p.comp h) 0 = p.comp late := ContinuousMap.ext fun t => by
    change p (halve (lsup (edge 0 t)) (linf (edge 0 t)))=p (Dyadic.r t)
    rw [(e0 t).1,(e0 t).2]
    apply congrArg p;apply Subtype.ext;change (1+(t:ℝ))/2=((t:ℝ)+1)/2;ring
  have g := triangle (p.comp h)
  rw [e,a,b] at g
  exact g.symm

#print axioms square
#print axioms halves

end LabelledSquare.Chain
