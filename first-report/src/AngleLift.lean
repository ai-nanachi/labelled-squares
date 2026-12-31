/- Angle lifts for polygonal walks on the four-by-four board.
   The angle convention uses column + i * row. The complex plane here
   is a copy of the plane with increasing row as its second coordinate.
   In particular reflecting the vertical coordinate changes the sign. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
open scoped Real unitInterval
namespace LabelledSquare.Winding

/-- The chart cut along the positive real ray. Its value on that ray
    agrees with the limiting value from the lower half-plane. -/
def phase (z : ℂ) : ℝ := (-z).arg - π

def period (k : ℤ) : ℝ := k • (2 * π)

theorem period_mod (k : ℤ) : (period k : Real.Angle) = 0 := by
  rw [period,Real.Angle.coe_zsmul,Real.Angle.coe_two_pi,smul_zero]

theorem period_add (k l : ℤ) : period (k+l)=period k + period l := by
  exact add_smul k l (2 * π)

theorem period_inj {k l : ℤ} (h : period k=period l) : k=l := by
  unfold period at h
  rw [zsmul_eq_mul,zsmul_eq_mul] at h
  have pos : 0 < 2 * π := Real.two_pi_pos
  exact_mod_cast mul_right_cancel₀ pos.ne' h

theorem phase_mod {z : ℂ} (hz : z≠0) : (phase z : Real.Angle) = (z.arg : Real.Angle) := by
  rw [phase,Real.Angle.coe_sub,Complex.arg_neg_coe_angle hz,add_sub_cancel_right]

/-- Relative argument lift, with both endpoints specified even for an open walk. -/
def Lift {z w : ℂ} (p : Path z w) (k : ℤ) : Prop :=
  ∃ a : Path (phase z) (phase w + period k),
    ∀ t, p t ≠ 0 ∧ (a t : Real.Angle) = ((p t).arg : Real.Angle)

variable {x y z : ℂ} {p : Path x y} {q : Path y z} {k l : ℤ}

theorem Lift.refl (hx : x ≠ 0) : Lift (Path.refl x) 0 := by
  have e : phase x + period 0=phase x := by simp [period]
  exact ⟨(Path.refl (phase x)).cast rfl e,fun _ => ⟨hx, phase_mod hx⟩⟩

theorem Lift.trans (h : Lift p k) (g : Lift q l) : Lift (p.trans q) (k+l) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have e : phase z + period (k+l)= phase z + period l + period k := by
    rw [period_add,add_comm (period k) (period l),add_assoc]
  let b' : Path (phase y+period k) (phase z+period (k+l)) :=
    (b.map (continuous_id.add (continuous_const (y:=period k)))).cast rfl e
  refine ⟨a.trans b',fun t => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact ha _
  · rename_i gt
    let u : I := ⟨2 * (t:ℝ)-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 gt).le,t.property.2⟩⟩
    refine ⟨(hb u).1,?_⟩
    change ((b u + period k : ℝ) : Real.Angle) = ((q u).arg : Real.Angle)
    rw [Real.Angle.coe_add,period_mod,add_zero,(hb u).2]

/-- A straight segment with the actual affine parameter. -/
def line (x y : ℂ) : Path x y where
  toFun u := (1 - (u:ℝ)) • x + (u:ℝ) • y
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem line_re (x y : ℂ) (t : I) :
    (line x y t).re = (1-(t:ℝ))*x.re+(t:ℝ)*y.re := by
  change ((1 - (t:ℝ)) • x + (t:ℝ) • y).re = _
  simp

theorem line_im (x y : ℂ) (t : I) :
    (line x y t).im = (1-(t:ℝ))*x.im+(t:ℝ)*y.im := by
  change ((1 - (t:ℝ)) • x + (t:ℝ) • y).im = _
  simp

def side (z : ℂ) : ℤ := if 0 < z.im then 1 else 0

theorem right_phase {z : ℂ} (h : 0 < z.re) :
    phase z = z.arg - period (side z) := by
  unfold phase side
  split
  · rename_i s
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos s,period,one_smul]
    ring
  · rename_i s
    rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr
      (or_iff_not_imp_left.mpr (fun i => ⟨le_antisymm (not_lt.mp s) (not_lt.mp i),h⟩)),
      period,zero_smul]
    ring

theorem right_lift (hr : ∀ t, 0 < (p t).re) : Lift p (side y - side x) := by
  have h : Continuous (fun t => (p t).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (Or.inl (hr t))).comp p.continuous.continuousAt
  let a : Path (phase x) (phase y + period (side y-side x)) :=
    { toFun := fun t => (p t).arg - period (side x)
      continuous_toFun := h.sub continuous_const
      source' := by rw [p.source,right_phase (by simpa using hr 0)]
      target' := by
        rw [p.target,right_phase (by simpa using hr 1)]
        unfold period
        rw [sub_smul]
        abel }
  refine ⟨a,fun t => ⟨?_,?_⟩⟩
  · intro h0
    have := hr t
    simp [h0] at this
  · change (((p t).arg - period (side x) : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_sub,period_mod,sub_zero]

theorem cut_lift (hc : ∀ t, -(p t) ∈ Complex.slitPlane) : Lift p 0 := by
  have h : Continuous (fun t => (-(p t)).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (hc t)).comp (f:=fun u => -p u) (x:=t) p.continuous.neg.continuousAt
  let a : Path (phase x) (phase y + period 0) :=
    { toFun := fun t => phase (p t)
      continuous_toFun := h.sub continuous_const
      source' := by rw [p.source]
      target' := by simp [period] }
  refine ⟨a,fun t => ?_⟩
  have nz : p t ≠ 0 := by
    intro he
    have h' := hc t
    simp [he,Complex.slitPlane] at h'
  exact ⟨nz,phase_mod nz⟩

/-- Along each axis-parallel unit step avoiding zero, both endpoints
    belong to one common open half-plane. -/
def Apart (x y : ℂ) :=
  (0 < x.re ∧ 0 < y.re) ∨
  (x.re < 0 ∧ y.re < 0) ∨
  (0 < x.im ∧ 0 < y.im) ∨
  (x.im < 0 ∧ y.im < 0)

theorem convex_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : I) :
    0 < (1-(t:ℝ))*a+(t:ℝ)*b := by
  rcases t.property.2.eq_or_lt with h|h
  · rw [h];simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
      (mul_nonneg t.property.1 hb.le)

theorem convex_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) (t : I) :
    (1-(t:ℝ))*a+(t:ℝ)*b < 0 := by
  have e := convex_pos (neg_pos.mpr ha) (neg_pos.mpr hb) t
  rw [mul_neg,mul_neg,← neg_add,neg_pos] at e
  exact e

theorem line_lift (a : Apart x y) :
    Lift (line x y) (if 0 < x.re then side y - side x else 0) := by
  rcases a with r|r|r|r
  · rw [ite_eq_left r.1]
    apply right_lift
    intro t
    rw [line_re]
    exact convex_pos r.1 r.2 t
  · rw [ite_eq_right (not_lt.mpr r.1.le)]
    apply cut_lift
    intro t
    left
    rw [Complex.neg_re,line_re]
    exact neg_pos.mpr (convex_neg r.1 r.2 t)
  · simp only [side,ite_eq_left r.1,ite_eq_left r.2,sub_self,ite_self]
    apply cut_lift
    intro t
    right
    rw [Complex.neg_im,line_im]
    exact neg_ne_zero.mpr (convex_pos r.1 r.2 t).ne'
  · simp only [side,ite_eq_right (not_lt.mpr r.1.le),ite_eq_right (not_lt.mpr r.2.le),sub_self,ite_self]
    apply cut_lift
    intro t
    right
    rw [Complex.neg_im,line_im]
    exact neg_ne_zero.mpr (convex_neg r.1 r.2 t).ne


/-- The ordinary covering of directions by the real line. -/
theorem cover : IsCoveringMap ((↑) : ℝ → Real.Angle) := by
  change IsCoveringMap ((↑) : ℝ → AddCircle (2 * π))
  exact AddCircle.isCoveringMap_coe _

/-- The direction map is continuous on any path for which a lift exists. -/
def direction (h : Lift p k) : C(I,Real.Angle) where
  toFun := fun t => ((p t).arg : Real.Angle)
  continuous_toFun := by
    obtain ⟨a,ha⟩ := h
    have e : (fun t => ((p t).arg : Real.Angle)) =
        (fun t => (a t : Real.Angle)) := funext fun t => (ha t).2.symm
    rw [e]
    exact Real.Angle.continuous_coe.comp a.continuous

theorem direction_zero (h : Lift p k) :
    direction h 0 = ((phase x : ℝ) : Real.Angle) := by
  change ((p 0).arg : Real.Angle) = _
  obtain ⟨a,ha⟩ := h
  rw [← (ha 0).2,a.source]

theorem lifted_endpoint (h : Lift p k) :
    cover.liftPath (direction h) (phase x) (direction_zero h) 1 =
      phase y + period k := by
  obtain ⟨a,ha⟩ := h
  have e : (fun t => a t) = cover.liftPath
      (direction (p:=p) (k:=k) ⟨a,ha⟩) (phase x) (direction_zero ⟨a,ha⟩) :=
    (cover.eq_liftPath_iff _).mpr ⟨a.continuous,funext fun t => (ha t).2,a.source⟩
  rw [← e]
  exact a.target

/-- Homotopic directions with endpoints fixed give the same relative count. -/
theorem invariant {r : Path x y} (h : Lift p k) (g : Lift r l)
    (e : (direction h).HomotopicRel (direction g) {0,1}) : k = l := by
  have u := cover.liftPath_apply_one_eq_of_homotopicRel e (phase x)
    (direction_zero h) (direction_zero g)
  rw [lifted_endpoint h,lifted_endpoint g] at u
  exact period_inj (add_left_cancel u)

theorem unique (h : Lift p k) (g : Lift p l) : k = l := by
  apply invariant h g
  exact ContinuousMap.HomotopicRel.refl _

#print axioms invariant

end LabelledSquare.Winding
