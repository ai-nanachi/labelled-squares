/- Integrability of the original three-vacancy invariant on every
   carrier. No enumeration of the n! labellings occurs here. -/
import LocalEdge

noncomputable section
namespace LabelledSquare.Corners
open FourByFour FourByFour.Signal Box
variable {n : ℕ} {p : DF n} {x y z r : V n} {a b : D n}

theorem face_sum {s t u v : FourByFour.Board} {j k l m : List Move}
    {a b c d : ℕ}
    (f : play s j=some t) (g : play t k=some u)
    (h : play s l=some v) (i : play v m=some u)
    (face : Spin.Face a b c d)
    (word : j ++ k ++ undo m ++ undo l = Spin.lap a b c d) :
    fee f + fee g=fee h+fee i := by
  have fg := (Spin.play_append f k).trans g
  have fgi := (Spin.play_append fg (undo m)).trans (undo_play i)
  have c' := (Spin.play_append fgi (undo l)).trans (undo_play h)
  have zero : fee c'=0 := by
    have aux (w : List Move) (l' : play s w=some s) (e : w=Spin.lap a b c d) :
        fee l'=0 := by subst w;exact fee_face face l'
    exact aux _ c' word
  have e₃ : fee c'=fee fgi+fee (undo_play h) := fee_add fgi (undo_play h)
  have e₂ : fee fgi=fee fg+fee (undo_play i) := fee_add fg (undo_play i)
  have e₁ : fee fg=fee f+fee g := fee_add f g
  rw [e₃,e₂,e₁,fee_inv i,fee_inv h] at zero
  rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_zero] at zero
  exact sub_eq_iff_eq_add.mp zero

theorem commute (hx : At p x) (hy : At p y) (hr : At p r)
    (ne : a.1≠b.1)
    (g : Off a x y) (h : Off b y z) (j : Off b x r) (k : Off a r z) (v : Spin.V) :
    Spin.spin (one a x y ++ one b y z) v =
      Spin.spin (one b x r ++ one a r z) v := by
  unfold one
  rw [← off_num g ne.symm,← off_num k ne.symm,← off_num j ne,← off_num h ne]
  exact (Spin.slide_comm (hx.different hx ne) (hy.different hx ne)
    (hx.different hr ne) (hy.different hr ne) v).symm

theorem face_step (hx : At p x) (hy : At p y) (hr : At p r) (hz : At p z)
    (ab : a≠b) (g : Off a x y) (h : Off b y z) (j : Off b x r) (k : Off a r z) :
    edge a x y + edge b y z = edge b x r + edge a r z := by
  have opposite : x=y ↔ r=z := by
    constructor
    · intro e;subst y
      exact k.eq ((j a ab).symm.trans (h a ab))
    · intro e;subst z
      exact g.eq ((j a ab).trans (h a ab).symm)
  have parallel : x=r ↔ y=z := by
    constructor
    · intro e;subst r
      exact h.eq ((g b ab.symm).symm.trans (k b ab.symm))
    · intro e;subst z
      exact j.eq ((g b ab.symm).trans (k b ab.symm).symm)
  by_cases l : x=y
  · have u := opposite.mp l
    rw [l,u,edge_self,edge_self,add_zero,zero_add]
  by_cases w : x=r
  · have u := parallel.mp w
    rw [w,u,edge_self,edge_self,add_zero,zero_add]
  have p₁ := step_play hx hy g l
  have p₂ := step_play hy hz h (mt parallel.mpr w)
  have p₃ := step_play hx hr j w
  have p₄ := step_play hr hz k (mt opposite.mpr l)
  rw [edge_ok p₁,edge_ok p₂,edge_ok p₃,edge_ok p₄]
  by_cases eq : a.1=b.1
  · apply face_sum p₁ p₂ p₃ p₄ (outer_face hx hy hr ab eq g h j k l w)
    simp only [one,← eq];rfl
  · rw [← fee_add p₁ p₂,← fee_add p₃ p₄]
    exact fee_eq _ _ (commute hx hy hr eq g h j k)

theorem flat (p : DF n) : Flat (At p) edge :=
  ⟨fun hx hy a => hx.replace hy a,edge_line,face_step⟩

def link (x y : V n) := connect edge x y

theorem triangle (hx : At p x) (hy : At p y) (hz : At p z) :
    link x z = link x y + link y z :=
  (flat p).triangle hx hy hz

theorem single (hx : At p x) (hy : At p y) (g : Off a x y)
    (l : play (list x) (one a x y) = some (list y)) :
    link x y = fee l :=
  ((flat p).edge hx hy g).trans (edge_ok l)

#print axioms triangle
#print axioms single
end LabelledSquare.Corners
