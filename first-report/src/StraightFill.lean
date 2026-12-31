/- Straight interpolation into the ordered point space. No movement
   of the original squares is asserted during this contraction. -/
import Chamber
noncomputable section
open scoped unitInterval
namespace LabelledSquare.Chamber

variable {n : ℕ} {b : Plane n}

def interpolate (γ : Path b b) (s t : I) : Board n :=
  fun i d => (1-(s:ℝ)) * (γ t).val i d + (s:ℝ) * b.val i d

theorem linear_joint (γ : Path b b) :
    Continuous (fun z : I × I => interpolate γ z.1 z.2) := by
  have h := joint (fun _ _ => 0) γ
  have e : deform (fun _ _ => 0) γ = interpolate γ := by
    funext s t i d
    simp [deform,interpolate]
  rw [e] at h;exact h

variable {γ : Path b b} {s t : I} {i j : Fin n}

theorem Before.separate_line (h : Before b.val γ i j) (p : (0:ℝ)<s) :
    interpolate γ s t i ≠ interpolate γ s t j := by
  obtain ⟨d,a,w⟩ := h
  have e : interpolate γ s t i d < interpolate γ s t j d :=
    add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (w t) (sub_nonneg.mpr s.property.2))
      (mul_lt_mul_of_pos_left a p)
  exact fun g => e.ne (congrFun g d)

theorem linear_safe (h : Compatible b.val γ) (s t : I) :
    Function.Injective (interpolate γ s t) := by
  by_cases a : s=0
  · subst s
    rw [show interpolate γ 0 t=(γ t).val by funext i d;simp [interpolate]]
    exact (γ t).property
  have p : (0:ℝ)<s := lt_of_le_of_ne s.property.1 (fun d => a (Subtype.ext d.symm))
  intro i j h'
  by_contra g
  exact (h i j g).elim (fun k => k.separate_line p h') (fun k => k.separate_line p h'.symm)

def linear_filling (h : Compatible b.val γ) : γ.Homotopy (Path.refl b) where
  toFun z := ⟨interpolate γ z.1 z.2, linear_safe h z.1 z.2⟩
  continuous_toFun := (linear_joint γ).subtype_mk _
  map_zero_left t := Subtype.ext (by funext i d; simp [interpolate])
  map_one_left t := Subtype.ext (by funext i d; simp [interpolate])
  prop' s t ht := by
    apply Subtype.ext
    funext i d
    rcases ht with rfl|rfl <;> simp [interpolate] <;> ring

#print axioms linear_safe
end LabelledSquare.Chamber
