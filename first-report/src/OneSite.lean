/- A metric guarantee on the entire motion, including the interiors of
   all slide segments. Motion of each square is measured relative to
   its own starting position. -/
import RealSolver

noncomputable section
namespace FourByFour.Schedule
open Compression LabelledSquare LabelledSquare.Motion LabelledSquare.Reading
open LabelledSquare.Projection LabelledSquare.Statement
open scoped unitInterval

variable {n : Nat} {p : Sites n} {x : Nat} {i : Fin n} {d : Fin 2} {w : Script}

theorem front_limit (h : limited d x (p i) w=true) :
    digit x d ≤ digit (p i) d+1 ∧ digit (p i) d ≤ digit x d+1 := by
  cases w <;> simp only [limited,closeDigit,Bool.and_eq_true,decide_eq_true_eq] at h
  · exact h
  · exact h.1

theorem local_track (h : limited d x (p i) w=true) (t : I) :
    |motion p w t i d - digit x d| ≤ 1 := by
  have a := front_limit (p:=p) (i:=i) h
  rw [abs_sub_le_iff]
  induction w generalizing p t with
  | nil =>
    change (digit (p i) d:ℝ)-(digit x d:ℝ) ≤ 1 ∧
           (digit x d:ℝ)-(digit (p i) d:ℝ) ≤ 1
    rw [sub_le_iff_le_add',sub_le_iff_le_add']
    exact_mod_cast And.intro a.2 a.1
  | cons m w ih =>
    have l : limited d x (after p m i) w=true :=
      (Bool.and_eq_true_iff.mp h).2
    have b := front_limit (p:=after p m) (i:=i) l
    change ((straight p (after p m)).trans (motion (after p m) w)) t i d -
        (digit x d:ℝ) ≤ 1 ∧ (digit x d:ℝ) -
        ((straight p (after p m)).trans (motion (after p m) w)) t i d ≤ 1
    rw [Path.trans_apply]
    split
    · have k (u : I) :
          straight p (after p m) u i d - (digit x d:ℝ) ≤ 1 ∧
          (digit x d:ℝ) - straight p (after p m) u i d ≤ 1 := by
        have j := le_between (Nat.sub_le_iff_le_add.mpr a.1)
          (Nat.sub_le_iff_le_add.mpr b.1) u
        have e : (digit x d:ℝ) ≤ ((digit x d-1:ℕ):ℝ)+1 := by
          exact_mod_cast (show digit x d ≤ digit x d-1+1 by omega)
        have r := between_le a.2 b.2 u
        rw [Nat.cast_add,Nat.cast_one] at r
        rw [sub_le_iff_le_add',sub_le_iff_le_add']
        exact ⟨r,le_trans e (add_le_add_left j 1)⟩
      exact k _
    · exact ih l _ b

def Bounded (o : Origin 13) {w : Script} (e : play o.home w=some o.home) (r : ℝ) : Prop :=
  ∀ (t : I) (i : Fin 13) (d : Fin 2),
    |((pointLoop (onBoard o.good o.size) e) t).val i d -
      (gridCentres 13 (home (onBoard o.good o.size))).val i d| ≤ r

theorem unit_bound (o : Origin 13) (s : solve (gaps o.home)=some w)
    (e : play o.home w=some o.home) : Bounded o e 1 := by
  intro t j c
  let u := seats o.home o.size
  have a := onBoard o.good o.size
  have m : u j∈gaps (gaps o.home) := by
    simp [gaps,show u j<16 from a.bound j,show u j∈o.home from a.mem j]
  have l := within_one (solver_spec o s).2.2 m c
  change |motion u w t j c + 1/2 - ((digit (u j) c:ℝ)+1/2)| ≤ 1
  rw [add_sub_add_right_eq_sub]
  exact local_track (p:=u) (i:=j) l t

theorem first_peak {a b : Nat} (z : adjacent a b=true) :
    ∃ d : Fin 2, |(digit b d:ℝ) - digit a d| = 1 := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at z
  have u : ∃ d : Fin 2, digit a d + 1 = digit b d ∨ digit b d + 1 = digit a d := by
    by_cases h : a/4=b/4
    · refine ⟨0,?_⟩; simp [digit];omega
    · refine ⟨1,?_⟩; simp [digit];omega
  obtain ⟨j,h|h⟩ := u
  · exact ⟨j,by rw [←h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]⟩
  · exact ⟨j,by rw [abs_sub_comm,←h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]⟩

theorem first_slide (o : Origin 13) {r : ℝ} (e : play o.home w=some o.home)
    (h : 0<w.length) (u : Bounded o e r) : 1 ≤ r := by
  cases w with
  | nil => simp at h
  | cons m w =>
    obtain ⟨adj,g,_⟩ := Spin.play_cons e
    obtain ⟨d,c⟩ := first_peak adj
    let v := seats o.home o.size
    have a : m.1 ∈ List.ofFn v := by rw [show List.ofFn v=o.home from seats_list _ _]; exact g
    obtain ⟨i,f⟩ := List.mem_ofFn.mp a
    let t : I := ⟨1/2,by constructor <;> norm_num⟩
    have at_mid : motion v (m::w) t=layout (after v m) := by
      change ((straight v (after v m)).trans (motion (after v m) w)) t = _
      rw [Path.trans_apply,dite_eq_left (show (t:ℝ)≤1/2 from le_rfl)]
      convert (straight v (after v m)).target using 2
      exact Subtype.ext (by change (2:ℝ)*(1/2)=1; norm_num)
    have z := u t i d
    change |motion v (m::w) t i d+1/2 - ((digit (v i) d:ℝ)+1/2)| ≤ r at z
    rw [add_sub_add_right_eq_sub,at_mid] at z
    simpa only [layout,after,f,jump,beq_self_eq_true,ite_true,c] using z

theorem optimal_size (o : Origin 13) (s : solve (gaps o.home)=some w)
    (e : play o.home w=some o.home) : IsLeast {r : ℝ | Bounded o e r} 1 := by
  refine ⟨unit_bound o s e,fun _ c => first_slide o e ?_ c⟩
  rw [(solver_spec o s).2.1]
  unfold slideNumber
  split <;> omega

/-- The optimum, the based contraction, and the exact displacement
    radius all hold for the very same executable witness. -/
theorem all_guarantees (o : Origin 13) :
    ∃ (u : Script) (e : play o.home u=some o.home),
      solve (gaps o.home)=some u ∧
      u.length=slideNumber (gaps o.home) ∧
      liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0 ∧
      IsLeast {k | NonzeroKernel o k} u.length ∧
      IsLeast {r : ℝ | Bounded o e r} 1 ∧
      Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
        (pointLoop (onBoard o.good o.size) e) ∧
      (pointLoop (onBoard o.good o.size) e).Homotopic (Path.refl _) := by
  obtain ⟨u,e,s,a,b,c,d,f⟩ := optimal_linear o
  exact ⟨u,e,s,(solver_spec o s).2.1,a,b,c,optimal_size o s e,d,f⟩

#print axioms all_guarantees

#print axioms unit_bound
#print axioms optimal_size
end FourByFour.Schedule
