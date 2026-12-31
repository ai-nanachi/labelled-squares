/- The target group and a based extension of the original Clifford
   invariant. A value is zero on unreachable components. No assumption
   of connectedness of the labelled graph is needed. -/
import Obstruction
import Crossings
import Mathlib.Algebra.Group.Basic

noncomputable section
namespace FourByFour.Signal
open Spin

/-- Image of the action of labelled loops based at start. -/
structure Value where
  act : V → V
  represented : ∃ w : List Move, Closed w ∧ act = spin w

namespace Value

theorem ext {x y : Value} (h : ∀ z, x.act z = y.act z) : x=y := by
  cases x;cases y;congr;exact funext h

def mul (x y : Value) : Value where
  act z := y.act (x.act z)
  represented := by
    obtain ⟨u,hu,a⟩ := x.represented
    obtain ⟨v,hv,b⟩ := y.represented
    exact ⟨_,hu.append hv,funext fun z => by rw [spin_app,← a,← b]⟩

def rev (x : Value) : Value :=
  let w := x.represented.choose
  ⟨spin (undo w),_,undo_play x.represented.choose_spec.1,rfl⟩

instance : Add Value := ⟨mul⟩
instance : Zero Value := ⟨⟨id,[],rfl,rfl⟩⟩
instance : Neg Value := ⟨rev⟩

instance : AddCommGroup Value where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  neg_add_cancel x := by
    apply ext
    intro z
    change x.act (spin (undo x.represented.choose) z) = z
    exact (congrFun x.represented.choose_spec.2 _).trans
      (forth (play_legal x.represented.choose_spec.1).proper _)
  add_comm x y := by
    obtain ⟨u,hu,a⟩ := x.represented
    obtain ⟨v,hv,b⟩ := y.represented
    apply ext
    intro z
    change y.act (x.act z) = x.act (y.act z)
    rw [a,b,pure_comm hv hu]
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem act_add (x y : Value) (z : V) : (x+y).act z = y.act (x.act z) := rfl
theorem act_zero (z : V) : (0:Value).act z = z := rfl

end Value

variable {s t r : Board} {u v : List Move}

def measure (h : Closed u) : Value :=
  ⟨cube u,_,(h.append h).append h,funext fun z => by simp only [spin_app,cube]⟩

theorem measure_add (h : Closed u) (g : Closed v) :
    measure (h.append g) = measure h + measure g :=
  Value.ext (cube_app h g)

theorem detected : measure (u:=path) legal_closed ≠ 0 := by
  intro h
  let z : V := fun _ => Tri.p
  have e := congrArg (fun x : Value => x.act z 0) h
  change cube path z 0=z 0 at e
  rw [detect] at e
  exact (by decide : -Tri.p ≠ Tri.p) e

def Reach (s : Board) : Prop := ∃ p, play start p=some s

theorem Reach.extend (h : Reach s) (l : play s u=some t) : Reach t :=
  ⟨h.choose ++ u,(play_append h.choose_spec _).trans l⟩

theorem Reach.along (l : play s u=some t) : Reach s ↔ Reach t :=
  ⟨fun h => h.extend l,fun g => g.extend (undo_play l)⟩

def access (h : Reach s) : List Move := if s=start then [] else h.choose

theorem access_ok (h : Reach s) : play start (access h) = some s := by
  unfold access
  split
  · rename_i e;subst s;rfl
  · exact h.choose_spec

theorem circuit (h : Reach s) (k : Reach t) (l : play s u=some t) :
    Closed (access h ++ u ++ undo (access k)) :=
  (play_append ((play_append (access_ok h) u).trans l) _).trans (undo_play (access_ok k))

open scoped Classical in
def fee (l : play s u=some t) : Value :=
  if h : Reach s then measure (circuit h (h.extend l) l) else 0

theorem fee_here (h : Reach s) (k : Reach t) (l : play s u=some t) :
    fee l = measure (circuit h k l) := by
  rw [fee,dite_eq_left h]

theorem home (h : Closed u) : fee (s:=start) (u:=u) (t:=start) h = measure h := by
  have r : Reach start := ⟨[],rfl⟩
  erw [fee_here r r]
  apply Value.ext
  intro z
  change cube (access r ++ u ++ undo (access r)) z = cube u z
  simp [access,undo]

theorem fee_zero (s : Board) : fee (s:=s) (u:=[]) (t:=s) rfl = 0 := by
  unfold fee
  split
  · rename_i h
    apply Value.ext; intro z
    have b := (play_legal (access_ok h)).proper
    change cube (access h ++ [] ++ undo (access h)) z=z
    simp only [List.append_nil,cube,spin_app,back b]
  · rfl

theorem fee_add (l : play s u=some t) (m : play t v=some r) :
    fee ((play_append l v).trans m) = fee l + fee m := by
  by_cases a : Reach s
  · have b := a.extend l
    have c := b.extend m
    rw [fee_here a c,fee_here a b l,fee_here b c m,← measure_add]
    apply Value.ext;intro z
    have p := (play_legal (access_ok b)).proper
    change cube (access a ++ (u++v) ++ undo (access c)) z =
      cube ((access a ++ u ++ undo (access b)) ++ (access b ++ v ++ undo (access c))) z
    simp only [cube,spin_app,forth p]
  · have b := mt (Reach.along l).mpr a
    simp only [fee,dite_eq_right a,dite_eq_right b,add_zero]

theorem fee_eq (l : play s u=some t) (m : play s v=some t)
    (e : ∀ z, spin u z=spin v z) : fee l=fee m := by
  by_cases h : Reach s
  · have k := h.extend l
    rw [fee_here h k l,fee_here h k m]
    exact Value.ext (same_action e (access h) (undo (access k)))
  · simp only [fee,dite_eq_right h]

theorem fee_inv (l : play s u=some t) :
    fee (undo_play l) = -fee l := by
  have e := fee_eq ((play_append l (undo u)).trans (undo_play l))
    (s:=s) (t:=s) (v:=[]) rfl (fun z => by rw [spin_app]; exact back (play_legal l).proper z)
  rw [fee_add,fee_zero] at e
  exact neg_eq_of_add_eq_zero_right e |>.symm

theorem fee_face {a b c d : ℕ} (g : Face a b c d) (l : play s (lap a b c d)=some s) :
    fee l = 0 := by
  by_cases h : Reach s
  · erw [fee_here h h l,← fee_zero s,fee_here (u:=[]) h h]
    apply Value.ext
    intro z
    have m := circuit (u:=[]) h h rfl
    rw [List.append_nil] at m
    change cube (access h ++ lap a b c d ++ undo (access h)) z =
      cube (access h ++ [] ++ undo (access h)) z
    rw [List.append_nil]
    exact insert_trivial m (circuit h h l) (face_cube g) z
  · simp only [fee,dite_eq_right h]

#print axioms detected
#print axioms fee_add
#print axioms fee_face
end FourByFour.Signal
