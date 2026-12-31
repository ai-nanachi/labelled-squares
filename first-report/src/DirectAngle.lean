/- A light dependency path for all legal slide words. The original
   Witness file supplies the data and rules of play unchanged.
   The first four local lemmas agree with WalkAngle. We will not need
   the group presentation or a hypothesis that the number of tiles is 12/13. -/
import Witness
import AngleLift

noncomputable section
open scoped Real unitInterval
namespace LabelledSquare.Winding
open FourByFour

def delta (x y : ℕ) : ℂ :=
  ⟨((x%4:ℕ):ℝ) - ((y%4:ℕ):ℝ), ((x/4:ℕ):ℝ) - ((y/4:ℕ):ℝ)⟩

theorem delta_ne {x y : ℕ} (ne : x≠y) : delta x y ≠ 0 := by
  intro h
  have u := congrArg Complex.re h
  have v := congrArg Complex.im h
  simp only [delta,Complex.zero_re,Complex.zero_im,sub_eq_zero,Nat.cast_inj] at u v
  omega

theorem cross_eq (x y u v : ℕ) :
    cross x y u v =
      if 0 < (delta x y).re then side (delta u v) - side (delta x y) else 0 := by
  simp only [FourByFour.cross,side,delta,sub_pos,Nat.cast_lt,gt_iff_lt]
  split_ifs <;> omega

def axis (x y u v : ℕ) : Prop :=
  (y%4 < x%4 ∧ v%4 < u%4) ∨ (x%4 < y%4 ∧ u%4 < v%4) ∨
  (y/4 < x/4 ∧ v/4 < u/4) ∨ (x/4 < y/4 ∧ u/4 < v/4)

theorem common_side {x y a b : ℕ} (adj : adjacent a b=true) (ne : x≠y)
    (bx : x≠b) (by' : y≠b) :
    axis x y (jump (a,b) x) (jump (a,b) y) := by
  simp only [adjacent, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at adj
  simp only [axis,jump,beq_iff_eq]
  split_ifs <;> omega

theorem move_lift {x y a b : ℕ} (adj : adjacent a b=true) (ne : x≠y)
    (bx : x≠b) (by' : y≠b) :
    Lift (line (delta x y) (delta (jump (a,b) x) (jump (a,b) y)))
      (cross x y (jump (a,b) x) (jump (a,b) y)) := by
  rw [cross_eq]
  apply line_lift
  simpa only [Apart,delta,sub_pos,sub_neg,Nat.cast_lt,axis] using common_side adj ne bx by'

/-- Recursive concatenation, with a constant final tail. -/
def polygon (x y : ℕ) : (w : List Move) →
    Path (delta x y) (delta (trace x w) (trace y w))
  | [] => Path.refl _
  | m::w => (line _ (delta (jump m x) (jump m y))).trans
                (polygon (jump m x) (jump m y) w)

variable {s t : FourByFour.Board} {x y : ℕ} {w : List Move}

theorem legal_cons {a b : ℕ} (leg : play s ((a,b)::w) = some t) :
    adjacent a b = true ∧ a ∈ s ∧ b ∉ s ∧ play (s.map (jump (a,b))) w = some t := by
  rw [play] at leg
  split at leg
  · rename_i h
    simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at h
    exact ⟨h.1.1,h.1.2,
      fun u => Bool.false_ne_true (h.2.symm.trans (List.contains_iff_mem.mpr u)),leg⟩
  · contradiction

theorem jump_inj {a b : ℕ} (ne : x≠y) (bx : x≠b) (by' : y≠b) :
    jump (a,b) x ≠ jump (a,b) y := by
  simp only [jump,beq_iff_eq]
  split_ifs <;> omega

theorem play_traces (leg : play s w = some t) : s.map (fun i => trace i w) = t := by
  induction w generalizing s with
  | nil => simp [play] at leg; simpa [trace] using leg
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    have h := ih (legal_cons leg).2.2.2
    rw [List.map_map] at h
    exact h

theorem baseFixed (leg : play s w=some s) (hx : x∈s) : trace x w=x := by
  have e := play_traces leg
  clear leg
  induction s with
  | nil => contradiction
  | cons a s ih =>
    simp only [List.map_cons,List.cons.injEq] at e
    rcases List.mem_cons.mp hx with rfl|h
    · exact e.1
    · exact ih h e.2

theorem turns_lift (leg : play s w = some t) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    Lift (polygon x y w) (turns x y w) := by
  induction w generalizing s x y with
  | nil => exact Lift.refl (delta_ne ne)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,_,hb,hw⟩ := legal_cons leg
    have bx : x≠b := fun e => hb (e ▸ hx)
    have by' : y≠b := fun e => hb (e ▸ hy)
    have sk := ih hw (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) (jump_inj ne bx by')
    rw [polygon,turns]
    exact (move_lift adj ne bx by').trans sk

def loop (leg : play s w=some s) (hx : x∈s) (hy : y∈s) :
    Path (delta x y) (delta x y) :=
  (polygon x y w).cast rfl (by rw [baseFixed leg hx,baseFixed leg hy])

theorem closed_lift (leg : play s w=some s) (hx : x∈s) (hy : y∈s) (ne : x≠y) :
    Lift (loop leg hx hy) (turns x y w) := by
  obtain ⟨a,ha⟩ := turns_lift leg hx hy ne
  exact ⟨a.cast rfl (by rw [baseFixed leg hx,baseFixed leg hy]),ha⟩

theorem winding_iff (leg : play s w=some s) (hx : x∈s) (hy : y∈s) (ne : x≠y)
    (k : ℤ) : Lift (loop leg hx hy) k ↔ k = turns x y w := by
  have h := closed_lift leg hx hy ne
  exact ⟨fun g => unique g h,fun e => e.symm ▸ h⟩

#print axioms winding_iff
end LabelledSquare.Winding
