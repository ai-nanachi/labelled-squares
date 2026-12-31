/- A complete lift of the cellular loop group to an abelian
   small-scale two-point function on the continuous grid. -/
import GaugeValue
import OneStep

noncomputable section
namespace LabelledSquare.Reading
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Corners Box
variable {n : ℕ} (o : Origin n) (hn : Allowed n)
variable {c : DF n} {x y z r : V n} {i : Fin n} {a b : D n}

theorem down_square (hx : At c x) (hy : At c y) (hr : At c r) (hz : At c z)
    (g : Off (i,0) x y) (h : Off (i,1) y z)
    (j : Off (i,1) x r) (k : Off (i,0) r z)
    (l : x≠y) (m : x≠r) (u : y≠z) (v : r≠z)
    (down : x (i,1)+1=r (i,1)) :
    costAxis o hn (i,0) x y + costAxis o hn (i,1) y z =
      costAxis o hn (i,1) x r + costAxis o hn (i,0) r z := by
  have e₁ : num r i=num x i+4 := by
    unfold num;rw [← j (i,0) (by simp),← down];omega
  have e₂ : num z i=num y i+4 := by
    unfold num;rw [← h (i,0) (by simp),← k (i,1) (by simp),← g (i,1) (by simp),← down];omega
  have sameRow : num x i/4=num y i/4 := by
    have := hx.bound (i,0);have := hy.bound (i,0)
    unfold num; rw [← g (i,1) (by simp)];omega
  have vacancy : num y i+4 ∉ Corners.list x := by
    intro hit
    obtain ⟨a,e⟩ := List.mem_ofFn.mp hit
    rw [← e₂] at e
    by_cases d : a=i
    · subst a
      have he := (hx.digits hz e).2
      have e' := k (i,1) (by simp)
      omega
    exact hx.different hz d e
  have p : Legal n (Corners.list x) (num x i) (num x i+4) := by
    rw [← e₁]; exact legal hx hr j m
  have q : Legal n (Corners.list x) (num x i) (num y i) := legal hx hy g l
  simp only [costAxis,ite_eq_right l,ite_eq_right m,ite_eq_right u,ite_eq_right v]
  rw [← take_add o hn (step_play hx hy g l),← take_add o hn (step_play hx hr j m)]
  apply take_equal
  simp only [one,e₁,e₂]
  exact .symm (.tile p q sameRow vacancy)

theorem any_tile (hx : At c x) (hy : At c y) (hr : At c r) (hz : At c z)
    (g : Off (i,0) x y) (h : Off (i,1) y z)
    (j : Off (i,1) x r) (k : Off (i,0) r z)
    (l : x≠y) (m : x≠r) (u : y≠z) (v : r≠z) :
    costAxis o hn (i,0) x y + costAxis o hn (i,1) y z =
      costAxis o hn (i,1) x r + costAxis o hn (i,0) r z := by
  have e : x (i,1)≠r (i,1) := fun d => m (j.eq d)
  have := hx.close hr (i,1)
  have := hr.close hx (i,1)
  rcases (show x (i,1)+1=r (i,1) ∨ r (i,1)+1=x (i,1) by omega) with f|f
  · exact down_square o hn hx hy hr hz g h j k l m u v f
  have t := down_square o hn hr hz hx hy k h.symm j.symm g v (Ne.symm m) (Ne.symm u) l f
  rw [axis_rev o hn hy hz h,axis_rev o hn hx hr j] at t
  rw [← sub_eq_add_neg,neg_add_eq_sub,sub_eq_sub_iff_add_eq_add] at t
  exact t.symm.trans (add_comm _ _)

theorem axis_square (hx : At c x) (hy : At c y) (hr : At c r) (hz : At c z)
    (ab : a≠b) (g : Off a x y) (h : Off b y z) (j : Off b x r) (k : Off a r z) :
    costAxis o hn a x y + costAxis o hn b y z =
      costAxis o hn b x r + costAxis o hn a r z := by
  have opposite : x=y ↔ r=z := by
    constructor
    · intro e;subst y;exact k.eq ((j a ab).symm.trans (h a ab))
    · intro e;subst z;exact g.eq ((j a ab).trans (h a ab).symm)
  have parallel : x=r ↔ y=z := by
    constructor
    · intro e;subst r;exact h.eq ((g b ab.symm).symm.trans (k b ab.symm))
    · intro e;subst z;exact j.eq ((g b ab.symm).trans (k b ab.symm).symm)
  by_cases l : x=y
  · have u := opposite.mp l
    rw [l,u];simp [costAxis]
  by_cases m : x=r
  · have u := parallel.mp m
    rw [m,u];simp [costAxis]
  have rne := mt opposite.mpr l
  have yne := mt parallel.mpr m
  by_cases eq : a.1=b.1
  · obtain ⟨i,a⟩ := a; obtain ⟨i',b⟩ := b
    change i=i' at eq; subst i'
    have d : a≠b := fun f => ab (f ▸ rfl)
    rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact any_tile o hn hx hy hr hz g h j k l m yne rne
    · exact (any_tile o hn hx hr hy hz j k g h m l rne yne).symm
  · simp only [costAxis,ite_eq_right l,ite_eq_right m,ite_eq_right rne,ite_eq_right yne]
    rw [← take_add o hn (step_play hx hy g l),← take_add o hn (step_play hx hr j m)]
    exact parallel_paths o hn hx hy hr eq g h j k l m

theorem local_box (c : DF n) : Flat (At c) (costAxis o hn) :=
  ⟨fun x y => x.replace y,axis_line o hn,axis_square o hn⟩

def via (x y : DF n) := connect (costAxis o hn) (nearest x) (nearest y)
theorem law : Dyadic.Local (via o hn) :=
  fun c _ _ _ x y z => (local_box o hn c).triangle (near x) (near y) (near z)

#print axioms law
end LabelledSquare.Reading
