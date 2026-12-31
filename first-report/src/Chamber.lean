/- A contraction criterion in the plane of ordered points.

For each pair of labels choose one coordinate and an orientation in
which their weak order holds throughout the loop. Require one common
array taking all chosen inequalities strictly. A bump that vanishes on
the four sides of the parameter square separates all labels in its
interior. This gives a based nullhomotopy, not merely a statement
about pairwise winding. The intermediate points need not be centres
of disjoint unit squares. -/
import SquareGrid
import Mathlib.Topology.Homotopy.Path

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Chamber

variable {n : ℕ} {b : Plane n}

def Before (a : Board n) (γ : Path b b) (i j : Fin n) : Prop :=
  ∃ d, a i d < a j d ∧ ∀ t, (γ t).val i d ≤ (γ t).val j d

def Compatible (a : Board n) (γ : Path b b) : Prop :=
  ∀ i j, i ≠ j → Before a γ i j ∨ Before a γ j i

def bump (s t : I) : ℝ := (s:ℝ) * (1-s) * t * (1-t)

def deform (a : Board n) (γ : Path b b) (s t : I) : Board n :=
  fun i d => (1-(s:ℝ)) * (γ t).val i d + (s:ℝ) * b.val i d + bump s t * a i d

theorem deform_initial (a : Board n) (γ : Path b b) (t : I) :
    deform a γ 0 t = (γ t).val := by
  funext i d; simp [deform,bump]

theorem deform_final (a : Board n) (γ : Path b b) (t : I) :
    deform a γ 1 t = b.val := by
  funext i d; simp [deform,bump]

theorem deform_fixed (a : Board n) (γ : Path b b) (s t : I) (ht : t=0 ∨ t=1) :
    deform a γ s t = (γ t).val := by
  funext i d
  rcases ht with rfl|rfl <;> simp [deform,bump] <;> ring

theorem positive {s t : I} (s0 : s≠0) (s1 : s≠1) (t0 : t≠0) (t1 : t≠1) :
    0 < bump s t := by
  have l {u : I} (h : u≠0) : 0 < (u:ℝ) :=
    lt_of_le_of_ne u.property.1 (fun e => h (Subtype.ext e.symm))
  have r {u : I} (h : u≠1) : 0 < 1-(u:ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne u.property.2 (fun e => h (Subtype.ext e)))
  exact mul_pos (mul_pos (mul_pos (l s0) (r s1)) (l t0)) (r t1)

variable {a : Board n} {γ : Path b b} {s t : I} {i j : Fin n}

theorem Before.separate (h : Before a γ i j) (p : 0 < bump s t) :
    deform a γ s t i ≠ deform a γ s t j := by
  obtain ⟨d,lt,w⟩ := h
  have v : b.val i d ≤ b.val j d := by simpa using w 0
  have r : deform a γ s t i d < deform a γ s t j d :=
    add_lt_add_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left (w t) (sub_nonneg.mpr s.property.2))
      (mul_le_mul_of_nonneg_left v s.property.1))
      (mul_lt_mul_of_pos_left lt p)
  exact fun e => r.ne (congrFun e d)

theorem safe (h : Compatible a γ) (s t : I) :
    Function.Injective (deform a γ s t) := by
  by_cases s0 : s=0
  · rw [s0,deform_initial];exact (γ t).property
  by_cases s1 : s=1
  · rw [s1,deform_final];exact b.property
  by_cases edge : t=0 ∨ t=1
  · rw [deform_fixed a γ s t edge];exact (γ t).property
  rw [not_or] at edge
  have p := positive s0 s1 edge.1 edge.2
  intro i j e
  by_contra ne
  exact (h i j ne).elim (fun g => g.separate p e) (fun g => g.separate p e.symm)

theorem joint (a : Board n) (γ : Path b b) :
    Continuous (fun z : I × I => deform a γ z.1 z.2) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro d
  have c : Continuous (fun z : I × I => (γ z.2).val) :=
    continuous_subtypeVal.comp (γ.continuous.comp continuous_snd)
  have v := continuous_pi_iff.mp (continuous_pi_iff.mp c i) d
  change Continuous (fun z : I × I =>
    (1-(z.1:ℝ)) * (γ z.2).val i d + (z.1:ℝ) * b.val i d + bump z.1 z.2 * a i d)
  have u : Continuous (fun z : I × I => (z.1:ℝ)) := continuous_subtypeVal.comp continuous_fst
  have w : Continuous (fun z : I × I => (z.2:ℝ)) := continuous_subtypeVal.comp continuous_snd
  have u' := (continuous_const (y:=(1:ℝ))).sub u
  have w' := (continuous_const (y:=(1:ℝ))).sub w
  exact ((u'.mul v).add (u.mul continuous_const)).add
    ((((u.mul u').mul w).mul w').mul continuous_const)

def filling (h : Compatible a γ) : γ.Homotopy (Path.refl b) where
  toFun z := ⟨deform a γ z.1 z.2, safe h z.1 z.2⟩
  continuous_toFun := (joint a γ).subtype_mk _
  map_zero_left t := Subtype.ext (deform_initial a γ t)
  map_one_left t := Subtype.ext (deform_final a γ t)
  prop' s t ht := Subtype.ext (deform_fixed a γ s t ht)

theorem contract (h : Compatible a γ) : γ.Homotopic (Path.refl b) := ⟨filling h⟩

#print axioms contract
end LabelledSquare.Chamber
