/- Elementary legal edges and the two kinds of squares in a carrier.
   Labels are enumerated in fixed order, never sorted by current sites. -/
import Corners
import Signal

noncomputable section
namespace LabelledSquare.Corners
open FourByFour FourByFour.Signal Box
variable {n : ℕ} {p : DF n} {x y z r : V n} {a b : D n}

def one (a : D n) (x y : V n) : List Move := [(num x a.1,num y a.1)]

theorem jump_list (h : At p x) (g : At p y) (d : Off a x y) :
    (list x).map (jump (num x a.1,num y a.1)) = list y := by
  unfold list
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  by_cases e : i = a.1
  · subst i; simp [jump]
  · simp [jump,g.different h e,off_num d e]

theorem step_play (h : At p x) (g : At p y) (d : Off a x y) (ne : x≠y) :
    play (list x) (one a x y) = some (list y) := by
  have l : num x a.1 ∈ list x := List.mem_ofFn.mpr ⟨a.1,rfl⟩
  have j := h.axis_step g d ne
  have k : num y a.1 ∉ list x := by
    intro f
    obtain ⟨i,e⟩ := List.mem_ofFn.mp f
    by_cases s : i=a.1
    · subst i; exact (Spin.adj_data j).2.2.1 e
    · exact h.different g s e
  have u : (list x).contains (num y a.1) = false := by
    simpa using k
  unfold one
  rw [play]
  simp only [j,List.contains_iff_mem.mpr l,u,Bool.not_false,Bool.and_self,ite_true]
  rw [play,jump_list h g d]

open scoped Classical in
def edge (a : D n) (x y : V n) : Value :=
  if h : play (list x) (one a x y) = some (list y) then fee h else 0

theorem edge_ok (h : play (list x) (one a x y) = some (list y)) : edge a x y=fee h :=
  dite_eq_left h

theorem edge_self (a : D n) (x : V n) : edge a x x = 0 := by
  apply dite_eq_right
  intro h
  have g := (Spin.play_cons h).1
  exact (Spin.adj_data g).2.2.1 rfl

theorem edge_rev (hx : At p x) (hy : At p y) (d : Off a x y) :
    edge a y x = -edge a x y := by
  by_cases e : x=y
  · subst y; simp [edge_self]
  have l := step_play hx hy d e
  have k := step_play hy hx d.symm (Ne.symm e)
  rw [edge_ok l,edge_ok k]
  exact Signal.fee_inv l

theorem edge_line (hx : At p x) (hy : At p y) (hz : At p z)
    (d : Off a x y) (g : Off a y z) :
    edge a x z=edge a x y + edge a y z := by
  rcases hx.two hy hz a with k|k|k
  · rw [d.eq k,edge_self,zero_add]
  · rw [g.eq k,edge_self,add_zero]
  · have e := (d.trans g).eq k
    subst z; rw [edge_self,edge_rev hx hy d,add_neg_cancel]

theorem rectangle {c d u v : ℕ} (hc : c≤3) (hd : d≤3) (hu : u≤3) (hv : v≤3)
    (a : c+1=d ∨ d+1=c) (b : u+1=v ∨ v+1=u) :
    Spin.Face (c+4*u) (d+4*u) (d+4*v) (c+4*v) := by
  rcases a with a|a <;> rcases b with b|b
  · convert! Spin.unit_face (c+4*u) (by omega) (by omega) using 1 <;> omega
  · convert! (Spin.unit_face (c+4*v) (by omega) (by omega)).reverse.cycle using 1 <;> omega
  · convert! (Spin.unit_face (d+4*u) (by omega) (by omega)).cycle.reverse using 1 <;> omega
  · convert! (Spin.unit_face (d+4*v) (by omega) (by omega)).cycle.cycle using 1 <;> omega

theorem cell_face {i : Fin n} (hx : At p x) (hy : At p y) (hr : At p r)
    (g : Off (i,0) x y) (h : Off (i,1) y z)
    (j : Off (i,1) x r) (k : Off (i,0) r z) (l : x≠y) (w : x≠r) :
    Spin.Face (num x i) (num y i) (num z i) (num r i) := by
  have f : x (i,0) ≠ y (i,0) := fun t => l (g.eq t)
  have e : x (i,1) ≠ r (i,1) := fun t => w (j.eq t)
  have a := hx.close hy (i,0);have b := hy.close hx (i,0)
  have c := hx.close hr (i,1);have d := hr.close hx (i,1)
  unfold num
  rw [← g (i,1) (by simp),← h (i,0) (by simp),
    ← k (i,1) (by simp),← j (i,0) (by simp)]
  exact rectangle (hx.bound _) (hy.bound _) (hx.bound _) (hr.bound _) (by omega) (by omega)

theorem outer_face (hx : At p x) (hy : At p y) (hr : At p r)
    (ab : a≠b) (eq : a.1=b.1) (g : Off a x y) (h : Off b y z)
    (j : Off b x r) (k : Off a r z) (l : x≠y) (w : x≠r) :
    Spin.Face (num x a.1) (num y a.1) (num z a.1) (num r a.1) := by
  obtain ⟨i,a⟩ := a; obtain ⟨i',b⟩ := b
  change i=i' at eq; subst i'
  have d : a≠b := fun f => ab (f ▸ rfl)
  rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cell_face hx hy hr g h j k l w
  · exact (cell_face hx hr hy j k g h w l).reverse

end LabelledSquare.Corners
