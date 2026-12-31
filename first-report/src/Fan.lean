/- A short continuous segment admits a straight cone to the
   rounded initial vertex. This is true even as its carrier changes. -/
import Hull

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Hull
open Corners
variable {n : ℕ} {x y z : Board n} {c : DF n} {γ : C(I,DF n)}

def cap (x : Board n) (γ : C(I,DF n))
    (h : ∀ u t, Grid (mix x (γ u).val t)) : C(I × I,DF n) where
  toFun v := ⟨mix x (γ v.1).val v.2,h _ _⟩
  continuous_toFun :=
    (mix_cont continuous_const (continuous_subtypeVal.comp
      (γ.continuous.comp continuous_fst)) continuous_snd).subtype_mk _

/-- The two straight ends may lie in different carriers. -/
theorem fan (h : ∀ u t, Grid (mix x (γ u).val t))
    (l r : C(I,DF n))
    (hl : ∀ t, (l t).val=mix x (γ 0).val t)
    (hr : ∀ t, (r t).val=mix x (γ 1).val t) :
    Chain.val r=Chain.val l+Chain.val γ := by
  let d : DF n := ⟨x,by simpa using h 0 0⟩
  let F := cap x γ h
  have a := Chain.square F
  have b : (⟨fun t => F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,DF n)) = ContinuousMap.const _ d :=
    ContinuousMap.ext fun t => Subtype.ext (mix_left ..)
  have t : (⟨fun t => F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,DF n)) = γ := ContinuousMap.ext fun t => Subtype.ext (mix_right ..)
  have u : (⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(I,DF n)) = l := ContinuousMap.ext fun t => Subtype.ext (hl t).symm
  have v : (⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(I,DF n)) = r := ContinuousMap.ext fun t => Subtype.ext (hr t).symm
  rw [b,t,u,v,Chain.constant,zero_add] at a
  exact a

theorem part_triangle (hx : Inside c x) (hy : Inside c y) (hz : Inside c z) :
    part hx hz=part hx hy+part hy hz := by
  apply fan (γ:=chord hy hz) (x:=x) (fun u t => (hx.mix (hy.mix hz u) t).grid)
  · intro t
    change mix x y t = mix x (mix y z 0) t
    rw [mix_left]
  · intro t
    change mix x z t = mix x (mix y z 1) t
    rw [mix_right]

theorem compare_inside (h : ∀ t, Inside c (γ t).val) :
    Chain.val γ = part (h 0) (h 1) := by
  have a := fan (γ:=γ) (x:=(γ 0).val) (fun u t => ((h 0).mix (h u) t).grid)
    (chord (h 0) (h 0)) (chord (h 0) (h 1)) (fun _ => rfl) (fun _ => rfl)
  change part (h 0) (h 1) = part (h 0) (h 0)+Chain.val γ at a
  rw [chord_zero,zero_add] at a
  exact a.symm

def tail (p : DF n) := part (corner (Corners.self p)) (centre_point p)

theorem short (h : ∀ t, dist (γ 0) (γ t)<1/2) :
    Chain.val γ =
      part (corner (near (p:=γ 1) (q:=γ 0) ((dist_comm _ _).trans_lt (h 1)))) (corner (Corners.self (γ 1)))
      + tail (γ 1) - tail (γ 0) := by
  have g (u : I) : Inside (γ u) (asBoard (nearest (γ 0))) :=
    corner (near ((dist_comm _ _).trans_lt (h u)))
  have z := fan (γ:=γ) (x:=asBoard (nearest (γ 0)))
    (fun u t => ((g u).mix (centre_point _) t).grid)
    (chord (g 0) (centre_point _)) (chord (g 1) (centre_point _)) (fun _ => rfl) (fun _ => rfl)
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact z.symm.trans (part_triangle (g 1) (corner (Corners.self _)) (centre_point _))

#print axioms short
end LabelledSquare.Hull
