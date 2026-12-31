/- Evaluate the singular cocycle on an arbitrary grid slide loop.
   In particular the 16-step witness has nonzero integral class
   in the actual space of labelled open unit squares. -/
import OneStep
import SingularValue

noncomputable section
open scoped unitInterval
open CategoryTheory
namespace LabelledSquare.Measurement
open LabelledSquare.Motion LabelledSquare.Winding LabelledSquare.Dyadic
open FourByFour FourByFour.Signal
variable {n : ℕ} {s t : FourByFour.Board} {p : Sites n} {w : List Move}

def run (h : OnBoard p s) (e : play s w=some t) (u : I) : DF n :=
  ⟨motion p w u,stays h e u⟩

theorem cont_run (h : OnBoard p s) (e : play s w=some t) : Continuous (run h e) :=
  (motion p w).continuous.subtype_mk _

theorem trans_l {X : Type} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z)
    (u : I) : (a.trans b) (l u)=a u := by
  rw [Path.trans_apply]
  split
  · apply congrArg a; apply Subtype.ext
    change 2*((u:ℝ)/2)=u;ring
  · rename_i g;exfalso;apply g
    change (u:ℝ)/2≤1/2;linarith [u.property.2]

theorem trans_r {X : Type} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z)
    (u : I) : (a.trans b) (r u)=b u := by
  rw [Path.trans_apply]
  split
  · rename_i g
    change ((u:ℝ)+1)/2 ≤ 1/2 at g
    have e : u=0 := Subtype.ext (show (u:ℝ)=0 by linarith [u.property.1])
    refine Eq.trans ?_ (show b u=y by rw [e,b.source]).symm
    refine Eq.trans ?_ a.target
    apply congrArg a; apply Subtype.ext
    change 2*(((u:ℝ)+1)/2)=1
    linarith [u.property.1]
  · apply congrArg b;apply Subtype.ext
    change 2*(((u:ℝ)+1)/2)-1=u;ring

theorem walk_total (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some t) :
    total increment (run h e) = fee e := by
  induction w generalizing s p with
  | nil =>
    have eq : s=t := Option.some.inj e
    subst t
    exact (Dyadic.const local_rule (home h)).trans (fee_zero s).symm
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,ha,hb,k⟩ := legal_cons e
    have step : play s [(a,b)] = some (s.map (jump (a,b))) := by
      rw [play]
      simp [adj,ha,hb,play]
    have f : List.ofFn (after p (a,b))=s.map (jump (a,b)) := by
      rw [← full,List.map_ofFn];rfl
    have f₁ : run h e ∘ l = drift (h.edge adj hb) := by
      funext u
      apply Subtype.ext
      exact trans_l (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    have f₂ : run h e ∘ r = run (h.next adj hb) k := by
      funext u
      apply Subtype.ext
      exact trans_r (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    rw [Dyadic.split local_rule (cont_run h e),f₁,f₂,
      step_total h full adj ha hb step,ih (h.next adj hb) f k]
    exact (fee_add step k).symm

end LabelledSquare.Measurement

namespace LabelledSquare.Thirteen
open LabelledSquare.Measurement LabelledSquare.Singular LabelledSquare.Dyadic
open FourByFour FourByFour.Signal

theorem value_witness :
    total (increment (n:=13)) tilesLoop = measure (u:=path) legal_closed :=
  (walk_total board list_labels legal_closed).trans (home (u:=path) legal_closed)

theorem grid_nonzero : inGrid ≠ 0 := by
  apply Singular.nontrivial (X:=DF 13) local_rule
  exact fun e => Signal.detected (value_witness.symm.trans e)

theorem singular_nonzero : inSquares ≠ 0 := same_nonzero.mpr grid_nonzero

theorem not_mono : ¬ Mono ((integral 1).map (centres 13)) :=
  obstruction_of_nonzero grid_nonzero

theorem not_iso : ¬ IsIso ((integral 1).map (centres 13)) := by
  intro h
  exact not_mono (by infer_instance)

#print axioms walk_total
#print axioms value_witness
#print axioms singular_nonzero
#print axioms not_iso
end LabelledSquare.Thirteen
