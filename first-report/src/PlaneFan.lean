/- Polygonal chains in the complement of all collision diagonals.
   The fallback in edge is never used on any geometric edge. -/
import Sectors

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

abbrev Group (n : ℕ) := Chain.Target (Points n)
def Good (p q : Frame n) := ∀ t, Function.Injective (line p q t)
def straight (p q : Frame n) (h : Good p q) : C(I,Points n) :=
  ⟨fun t => ⟨line p q t,h t⟩,
    (line_cont continuous_const continuous_const continuous_id).subtype_mk _⟩

open scoped Classical in
def edge (p q : Frame n) : Group n :=
  if h : Good p q then Chain.val (straight p q h) else 0

theorem valid (h : Good p q) : edge p q=Chain.val (straight p q h) := by
  simp only [edge,dite_eq_left h]

theorem eq_edge (c : C(I,Points n)) (h : ∀ t, (c t).val=line p q t) :
    Chain.val c=edge p q := by
  have d : Good p q := fun t => by rw [← h];exact (c t).property
  rw [valid d]
  exact congrArg _ (ContinuousMap.ext fun t => Subtype.ext (h t) : c=straight p q d)

theorem fan (p : Frame n) (γ : C(I,Points n)) (g : ∀ s, Good p (γ s).val) :
    edge p (γ 1).val=edge p (γ 0).val+Chain.val γ := by
  let F : C(I × I,Points n) :=
    ⟨fun u => ⟨line p (γ u.1).val u.2,g _ _⟩,
      (line_cont continuous_const (continuous_subtypeVal.comp
        (γ.continuous.comp continuous_fst)) continuous_snd).subtype_mk _⟩
  let d : Points n := ⟨p,by simpa using g 0 0⟩
  have a := Chain.square F
  have b : (⟨fun t => F (t,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,Points n)) = ContinuousMap.const _ d :=
    ContinuousMap.ext fun t => Subtype.ext (left ..)
  have t : (⟨fun t => F (t,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
      C(I,Points n)) = γ := ContinuousMap.ext fun t => Subtype.ext (right ..)
  have u : Chain.val ⟨fun t => F (0,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
      edge p (γ 0).val := eq_edge _ (fun _ => rfl)
  have v : Chain.val ⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩ =
      edge p (γ 1).val := eq_edge _ (fun _ => rfl)
  rw [b,t,u,v,Chain.constant,zero_add] at a
  exact a

theorem same (h : Function.Injective p) : edge p p=0 := by
  let x : Points n := ⟨p,h⟩
  rw [← eq_edge (ContinuousMap.const _ x) (p:=p) (q:=p) (fun t => (still p t).symm)]
  exact Chain.constant x

theorem flat (h : triangleOK p q r) : edge p r=edge p q+edge q r := by
  have ok' : Good q r := fun t => by simpa using across h t 1
  have e := fan p (straight q r ok') (across h)
  change edge p (line q r 1) = edge p (line q r 0) + _ at e
  rw [left,right,← valid ok'] at e
  exact e

def base (n : ℕ) : Frame n := fun i => ⟨0,i.val⟩
def turn (p q r : Frame n) : Group n := edge p q+edge q r-edge p r
def excess (p q : Frame n) : Group n := turn (base n) p q

theorem split (h : triangleOK p q r) : excess p r=excess p q+excess q r := by
  unfold excess turn
  rw [flat h]
  abel

theorem vanishes (h : triangleOK (base n) p q) : excess p q=0 :=
  sub_eq_zero.mpr (flat h).symm

theorem rotateBase {b : Frame n} (hp : triangleOK (base n) b p)
    (hq : triangleOK (base n) b q) : excess p q=turn b p q := by
  unfold excess turn
  rw [flat hp,flat hq];abel

def Wall (a b c d : Frame n) := triangleOK a b d ∧ triangleOK a c d

theorem prism {p' q' r' : Frame n}
    (h : Wall p q p' q') (k : Wall q r q' r') (l : Wall p r p' r') :
    turn p q r = turn p' q' r' := by
  have aux (a b c d : Frame n) (v : Wall a b c d) :
      edge a b = edge a c + edge c d - edge b d :=
    eq_sub_of_add_eq ((flat v.1).symm.trans (flat v.2))
  unfold turn
  rw [aux _ _ _ _ h,aux _ _ _ _ k,aux _ _ _ _ l]
  abel

#print axioms flat
#print axioms prism

end LabelledSquare.Crossing
