/- Winding integrals as singular one-cocycles. A chart value is
   subtracted at the endpoints of each path, so the value is an
   integer on every path, not only on a closed one. -/
import Characters

noncomputable section
open scoped unitInterval Real
open Convexity
namespace LabelledSquare.Angles
open LabelledSquare.Winding LabelledSquare.Singular LabelledSquare.Chain

theorem agree {a b c d : ℂ} {p : Path a b} {q : Path c d} (h : ∀ t, p t=q t) (k : ℤ) :
    Lift p k ↔ Lift q k := by
  have a' : a=c := p.source.symm.trans ((h 0).trans q.source)
  have b' : b=d := p.target.symm.trans ((h 1).trans q.target)
  subst c; subst d
  have e : p=q := Path.ext (funext h)
  rw [e]

def focus {a b : ℂ} (p : Path a b) (h : ∀ t, p t≠0) : C(I,Real.Angle) where
  toFun t := ((p t).arg : Real.Angle)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg_coe_angle (h t)).comp p.continuous.continuousAt

theorem exists_lift {a b : ℂ} (p : Path a b) (h : ∀ t, p t≠0) :
    ∃ k : ℤ, Lift p k := by
  have l : focus p h 0 = (phase a : Real.Angle) := by
    change ((p 0).arg : Real.Angle)=_
    simpa only [p.source] using (phase_mod (h 0)).symm
  let z := cover.liftPath (focus p h) (phase a) l
  have start : z 0 = phase a := cover.liftPath_zero ..
  have proj (t : I) : (z t : Real.Angle) = ((p t).arg : Real.Angle) :=
    congrFun (cover.liftPath_lifts (focus p h) (phase a) l) t
  have e : ((z 1 - phase b : ℝ) : Real.Angle)=0 := by
    rw [Real.Angle.coe_sub,proj 1,← phase_mod (h 1),p.target,sub_self]
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp e
  have fin : z 1=phase b + period k := by unfold period;rw [hk];abel
  exact ⟨k,⟨z,start,fin⟩,fun t => ⟨h t,proj t⟩⟩

def sidePath (i j : Fin 3) : Path (StdSimplex.single i : Δ₂) (StdSimplex.single j) where
  toFun := along _ _
  continuous_toFun := StdSimplex.continuous_convexCombPair _ _
  source' := along_zero _ _
  target' := along_one _ _

theorem ident (x : Δ₂) (s : I) : along x x s=x := by
  unfold along
  simp

theorem interpolate {a b : Δ₂} (p q : Path a b) :
    Continuous (fun z : I × I => along (p z.2) (q z.2) z.1) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,along,unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have wp := (StdSimplex.continuous_weights_apply ℝ i).comp (p.continuous.comp
    (continuous_snd (X:=I)))
  have wq := (StdSimplex.continuous_weights_apply ℝ i).comp (q.continuous.comp
    (continuous_snd (X:=I)))
  have f : Continuous (fun z : I × I => (z.1:ℝ)) := continuous_subtypeVal.comp continuous_fst
  exact ((continuous_const.sub f).mul wp).add (f.mul wq)

theorem same_ends {a b : Δ₂} (p q : Path a b) (F : C(Δ₂,ℂ)) (nz : ∀ t, F t≠0)
    {k m : ℤ} (hp : Lift (p.map F.continuous) k) (hq : Lift (q.map F.continuous) m) :
    k=m := by
  apply invariant hp hq
  refine ⟨{
    toFun := fun z => ((F (along (p z.2) (q z.2) z.1)).arg : Real.Angle)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (Complex.continuousAt_arg_coe_angle (nz (along (p z.2) (q z.2) z.1))).comp
      (x:=z) (f:=fun v : I × I => F (along (p v.2) (q v.2) v.1))
      (F.continuous.comp (interpolate p q)).continuousAt
  · intro t;dsimp only; rw [along_zero];rfl
  · intro t;dsimp only; rw [along_one];rfl
  · intro s t ht
    change ((F (along (p t) (q t) s)).arg : Real.Angle)=((F (p t)).arg : Real.Angle)
    rcases ht with h|h
    · have e : t=0 := h;rw [e,p.source,q.source,ident]
    · have e : t=1 := h;rw [e,p.target,q.target,ident]

variable {X : Type} [TopologicalSpace X]

structure Sensor (X : Type) [TopologicalSpace X] where
  f : C(X,ℂ)
  nz : ∀ x, f x≠0

namespace Sensor
variable (d : Sensor X)

def image (p : C(I,X)) : Path (d.f (p 0)) (d.f (p 1)) :=
  ⟨d.f.comp p,rfl,rfl⟩
def num (p : C(I,X)) := (exists_lift (d.image p) (fun t => d.nz (p t))).choose

theorem records (p : C(I,X)) : Lift (d.image p) (d.num p) :=
  (exists_lift (d.image p) (fun t => d.nz (p t))).choose_spec

theorem additive : Character.cocycle d.num := by
  intro c
  let F := d.f.comp c
  have h (k : Fin 3) : Lift
      ((sidePath (k.succAbove 0) (k.succAbove 1)).map F.continuous)
      (d.num (edgeMap c k)) := by
    refine (agree (p:=d.image (edgeMap c k)) (fun t => ?_) _).mp (d.records _)
    change d.f (c (edge k t)) = F (along _ _ t)
    rw [edge_eq];rfl
  have lo : Lift ((sidePath 0 1).map F.continuous) (d.num (edgeMap c 2)) := h 2
  have hi : Lift ((sidePath 1 2).map F.continuous) (d.num (edgeMap c 0)) := h 0
  have diag : Lift ((sidePath 0 2).map F.continuous) (d.num (edgeMap c 1)) := h 1
  have a := lo.trans hi
  rw [← Path.map_trans] at a
  exact same_ends _ _ F (fun t => d.nz (c t)) a diag

end Sensor

#print axioms Sensor.additive
end LabelledSquare.Angles
