/- The square identity for an arbitrary continuous square.
   Sum simultaneously at one sufficiently fine depth on the four sides,
   then use exact cancellation in the four smaller squares. -/
import Dyadic

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Dyadic
variable {X : Type} [PseudoMetricSpace X] {A : Type} [AddCommGroup A]

def patch (F : I × I → X) (i j : I → I) := fun z : I × I => F (i z.1,j z.2)
def row (F : I × I → X) (t : I) := fun u => F (u,t)
def col (F : I × I → X) (t : I) := fun u => F (t,u)

variable {F : I × I → X} {n : ℕ} {f : X → X → A}

theorem Fine.patch (h : Fine F (n+1)) {i j : I → I}
    (hi : ∀ x y, dist (i x) (i y) = dist x y * (1/2))
    (hj : ∀ x y, dist (j x) (j y) = dist x y * (1/2)) :
    Fine (Dyadic.patch F i j) n := by
  intro x y d
  apply h
  rw [Prod.dist_eq] at d
  rw [Prod.dist_eq,hi,hj,pow_succ]
  exact max_le (mul_le_mul_of_nonneg_right (le_trans (le_max_left ..) d) (by norm_num))
    (mul_le_mul_of_nonneg_right (le_trans (le_max_right ..) d) (by norm_num))

theorem Fine.row (h : Fine F n) (t : I) : Fine (Dyadic.row F t) n := by
  intro x y d
  apply h
  simpa [Prod.dist_eq] using d

theorem Fine.col (h : Fine F n) (t : I) : Fine (Dyadic.col F t) n := by
  intro x y d
  apply h
  simpa [Prod.dist_eq] using d

theorem four {u v w x a b c d e k l m : A}
    (ll : a+u=e+v) (rl : b+c=u+w) (lu : v+x=k+l) (ru : w+d=x+m) :
    (a+b)+(c+d)=(e+k)+(l+m) := by
  calc
    _ = a+(b+c)+d := by abel
    _ = (a+u)+(w+d) := by rw [rl];abel
    _ = e+(v+x)+m := by rw [ll,ru];abel
    _ = _ := by rw [lu];abel

theorem perimeter (h : Local f) (g : Fine F n) :
    sample f (row F 0) n + sample f (col F 1) n =
      sample f (col F 0) n + sample f (row F 1) n := by
  induction n generalizing F with
  | zero =>
    have near (x y : I × I) : dist (F x) (F y)<1/2 :=
      g _ _ (by rw [pow_zero,Prod.dist_eq];exact max_le (diameter ..) (diameter ..))
    have e (x y z : I × I) := h (F (0,0)) (F x) (F y) (F z) (near _ _) (near _ _) (near _ _)
    exact (e (0,0) (1,0) (1,1)).symm.trans (e (0,0) (0,1) (1,1))
  | succ n ih =>
    have ll := ih (g.patch dist_l dist_l)
    have rl := ih (g.patch dist_r dist_l)
    have lu := ih (g.patch dist_l dist_r)
    have ru := ih (g.patch dist_r dist_r)
    have rp (i j : I → I) (t : I) : row (patch F i j) t = row F (j t) ∘ i := rfl
    have cp (i j : I → I) (t : I) : col (patch F i j) t = col F (i t) ∘ j := rfl
    simp only [rp,cp,left,right,middle] at ll rl lu ru
    exact four ll rl lu ru

theorem square (h : Local f) (c : Continuous F) :
    total f (row F 0) + total f (col F 1) =
    total f (col F 0) + total f (row F 1) := by
  obtain ⟨n,g⟩ := can_sample c
  rw [compute h (g.row 0),compute h (g.col 1),compute h (g.col 0),compute h (g.row 1)]
  exact perimeter h g

theorem join {x y z : X} (h : Local f) (p : Path x y) (q : Path y z) :
    total f (p.trans q) = total f p + total f q := by
  have a : (p.trans q) ∘ l=p := by
    funext t
    rw [Function.comp_apply,Path.trans_apply]
    split
    · apply congrArg p; apply Subtype.ext
      change 2*((t:ℝ)/2)=t;ring
    · rename_i g;exfalso;apply g
      change (t:ℝ)/2≤1/2;linarith [t.property.2]
  have b : (p.trans q) ∘ r=q := by
    funext t
    rw [Function.comp_apply,Path.trans_apply]
    split
    · rename_i g
      change ((t:ℝ)+1)/2 ≤ 1/2 at g
      have e : t=0 := Subtype.ext (show (t:ℝ)=0 by linarith [t.property.1])
      refine Eq.trans ?_ (show q t=y by rw [e,q.source]).symm
      refine Eq.trans ?_ p.target
      apply congrArg p; apply Subtype.ext
      change 2*(((t:ℝ)+1)/2)=1
      linarith [t.property.1]
    · apply congrArg q;apply Subtype.ext
      change 2*(((t:ℝ)+1)/2)-1=t;ring
  rw [split h (p.trans q).continuous,a,b]

#print axioms square
#print axioms join
end LabelledSquare.Dyadic
