/- The relation around a face with three vacant corners. -/
import Cyclic
namespace FourByFour.Spin

def lap (a b c d : Nat) : List Move := [(a,b),(b,c),(c,d),(d,a)]
def raw4 (a b c d : Nat) (x : V) := r d a (r c d (r b c (r a b x)))

def flag (a b c d : Nat) : Bool :=
  sgn a b ^^ (sgn b c ^^ (sgn c d ^^ sgn d a))

theorem lap_formula (a b c d : Nat) (x : V) :
    spin (lap a b c d) x = pick (flag a b c d) (raw4 a b c d x) := by
  simp only [lap,spin_cons,move,spin_nil,slide, (rlin _ _).pick, vflip,raw4,flag]
  congr 1
  generalize sgn a b = i; generalize sgn b c = j; generalize sgn c d = k; generalize sgn d a = l
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem sandwich {a b c : Nat} (h : a ≠ b) (g : a ≠ c) (x : V) :
    e a (e b (e c (e a x))) = e b (e c x) := by
  rw [anti h, anti g,ee,e_neg,vnn]

theorem wrap {a b c d : Nat} (h : a ≠ b) (g : a ≠ c) (t : a ≠ d) (x : V) :
    e a (e b (e c (e d x))) = -e b (e c (e d (e a x))) := by
  rw [anti h,anti g,anti t,e_neg,e_neg,vnn,e_neg]

theorem sum4 (x y z p : V) :
    ((x+y)+(z+p)) + ((-p+z)+(-y+x)) = -(x+z) := by
  rw [vcomm (-p+z) (-y+x),shuffle,vcomm (-y) x,vcomm (-p) z, shuffle x y x, shuffle z p z]
  simp

theorem sum8 (x y z p q u v w : V) :
    ((x+y)+(z+p)) + ((q+u)+(v+w)) +
    (((-w+v)+(-u+q)) + ((-p+z)+(-y+x))) = -((x+z)+(q+v)) := by
  rw [vcomm ((-w+v)+(-u+q)),shuffle,sum4,sum4]
  simp

theorem raw4_eq {a b c d : Nat} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (x : V) :
    raw4 a b c d x = -((x+e c (e b x))+(e d (e c x)+e d (e b x))) := by
  unfold raw4 r
  simp only [e_add,ee]
  rw [wrap ad ac ab, sandwich ad ab, sandwich ad ac, sandwich ac ab, anti ab x, anti ac x, anti ad x]
  exact sum8 _ _ _ _ _ _ _ _

structure Face (a b c d : Nat) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  neg : flag a b c d = true

theorem Face.reverse {a b c d : Nat} (h : Face a b c d) : Face a d c b := by
  refine ⟨h.ad,h.ac,h.ab,Ne.symm h.cd,Ne.symm h.bd,Ne.symm h.bc,?_⟩
  have hn := h.neg
  unfold flag at *
  rw [sgn_rev (Ne.symm h.ad),sgn_rev h.cd,sgn_rev h.bc,sgn_rev h.ab]
  generalize sgn a b = i at *; generalize sgn b c = j at *
  generalize sgn c d = k at *; generalize sgn d a = l at *
  cases i <;> cases j <;> cases k <;> cases l <;> first | rfl | contradiction

theorem Face.cycle {a b c d : Nat} (h : Face a b c d) : Face b c d a := by
  refine ⟨h.bc,h.bd,Ne.symm h.ab,h.cd,Ne.symm h.ac,Ne.symm h.ad,?_⟩
  have hn := h.neg
  unfold flag at *
  rw [Bool.xor_comm (sgn a b)] at hn
  simpa only [Bool.xor_assoc] using hn

/-- Every unit grid face, and hence each of its eight readings, is covered. -/
theorem unit_face (i : Nat) (hi : i < 12) (hj : i%4 < 3) :
    Face i (i+1) (i+5) (i+4) := by
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have ht : (List.range 12).all (fun j => !decide (j%4 < 3) ||
      flag j (j+1) (j+5) (j+4)) = true := by decide +kernel
  simpa [hj] using List.all_eq_true.mp ht i (List.mem_range.mpr hi)

theorem signed4 {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a b c d) x = (x+e c (e b x))+(e d (e c x)+e d (e b x)) := by
  rw [lap_formula,h.neg,raw4_eq h.ab h.ac h.ad]
  exact vnn _

theorem inverse_sum {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a b c d) x + spin (lap a d c b) x = -x := by
  rw [signed4 h,signed4 h.reverse,anti h.cd,anti h.bc,anti h.bd]
  rw [shuffle,shuffle x _ x,shuffle (e d _) (e d _) (-e c _),double]
  simp
  rw [vassoc (-x),vcomm (e d _) (-e c _), shuffle (e c _) _ (-e c _) _,vcan]
  rw [vcomm (-e d _),vcan,vzero,vzero]

theorem lap_inverse {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a d c b) (spin (lap a b c d) x) = x := by
  have hh : Proper (lap a b c d) := by
    intro m hm
    simp [lap] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact h.ab
    · exact h.bc
    · exact h.cd
    · exact Ne.symm h.ad
  exact back hh x

theorem lap_square {a b c d : Nat} (h : Face a b c d) (x : V) :
    spin (lap a b c d) (spin (lap a b c d) x) = -spin (lap a b c d) x + -x := by
  have v := inverse_sum h (spin (lap a b c d) x)
  rw [lap_inverse h] at v
  rw [← v,vassoc,vcan,vzero]

def cube (w : List Move) (x : V) := spin w (spin w (spin w x))
theorem face_cube {a b c d : Nat} (h : Face a b c d) (x : V) : cube (lap a b c d) x = x := by
  rw [cube,lap_square h,lap_square h, vnadd,vnn,vnn,vcomm (spin _ _), vassoc,vcan,vzero]

#print axioms face_cube

end FourByFour.Spin
