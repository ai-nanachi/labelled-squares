/- The abelian edge-loop relation. All elementary deformations are allowed
at arbitrary positions. Cutting the corners of a face is obtained by inserting
a full boundary and deleting backtracks. Products are written in time order. -/
import Faces
namespace FourByFour.Spin

theorem cube_app {u v : List Move} (hu : Closed u) (hv : Closed v) (x : V) :
    cube (u++v) x = cube v (cube u x) := by
  simp only [cube,spin_app,pure_comm hu hv]

theorem same_action {u v : List Move} (he : ∀ y, spin u y = spin v y) (p q : List Move) (x : V) :
    cube (p ++ u ++ q) x = cube (p ++ v ++ q) x := by
  simp only [cube,spin_app,he]

theorem proper_part {p q : List Move} (hp : Proper (p++q)) : Proper p ∧ Proper q :=
  ⟨fun m h => hp m (List.mem_append.mpr (.inl h)),fun m h => hp m (List.mem_append.mpr (.inr h))⟩

theorem insert_trivial {p q c : List Move} (h : Closed (p++q)) (h' : Closed (p++c++q))
    (f : ∀ x, cube c x = x) (x : V) : cube (p++c++q) x = cube (p++q) x := by
  obtain ⟨hp,hq⟩ := proper_part (play_legal h).proper
  have hcomm (y : V) : spin c (spin p (spin q y)) = spin p (spin q (spin c y)) := by
    have he := pure_comm h' h (spin (undo p) y)
    simp only [spin_app,forth hp] at he
    exact cancel_spin hq he
  simp only [cube,spin_app, ← hcomm]
  unfold cube at f
  rw [f]

/-- H is the edge-loop relation used for the obstruction. H is allowed to
include extra invalid instances of cancellations and interchanges. This only
makes a non-equivalence result stronger. Loops in the face and abelian rules
are required to be named-tile loops. -/
inductive H : List Move → List Move → Prop
  | refl (u) : H u u
  | symm {u v} : H u v → H v u
  | trans {u v w} : H u v → H v w → H u w
  | cancel (p q : List Move) (a b : Nat) (hne : a ≠ b) :
      H (p++[(a,b),(b,a)]++q) (p++q)
  | disjoint (p q : List Move) (a b c d : Nat)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
      H (p++[(a,b),(c,d)]++q) (p++[(c,d),(a,b)]++q)
  | face (p q : List Move) (a b c d : Nat) (hf : Face a b c d)
      (h : Closed (p++q)) (h' : Closed (p++lap a b c d++q)) :
      H (p++lap a b c d++q) (p++q)
  | abelian {u v : List Move} (hu : Closed u) (hv : Closed v) : H (u++v) (v++u)
  | multiply {u v t s : List Move} (hu : Closed u) (hv : Closed v)
      (ht : Closed t) (hs : Closed s) : H u t → H v s → H (u++v) (t++s)

theorem invariant {u v : List Move} (he : H u v) (x : V) : cube u x = cube v x := by
  induction he generalizing x with
  | refl => rfl
  | symm _ ih => exact (ih x).symm
  | trans _ _ i j => exact (i x).trans (j x)
  | cancel p q a b h =>
    have e₁ : ∀ y, spin [(a,b),(b,a)] y = spin [] y := slide_rev h
    simpa only [List.append_nil] using same_action e₁ p q x
  | disjoint p q a b c d ac ad bc bd =>
    have e₁ : ∀ y, spin [(a,b),(c,d)] y = spin [(c,d),(a,b)] y :=
      fun y => (slide_comm ac bc ad bd y).symm
    exact same_action e₁ p q x
  | face p q a b c d hf h h' => exact insert_trivial h h' (face_cube hf) x
  | abelian hu hv =>
    unfold cube
    simp only [spin_app,pure_comm hu hv]
  | multiply hu hv ht hs _ _ i j =>
    rw [cube_app hu hv, cube_app ht hs, i,j]

#print axioms invariant
end FourByFour.Spin
