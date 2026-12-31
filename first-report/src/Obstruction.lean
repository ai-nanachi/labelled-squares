/- The explicit certificate. The kernel reduces each small identity.
The only uses of the lists w1, ... are as intermediate exact equalities. -/
import Functional
namespace FourByFour.Spin
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def w0 : Form := [(0,false)]
def w1 : Form := [(1056,false),(1088,false),(544,true),(576,true)]
def seg1 : List Move := [(9,5),(5,6),(10,9),(6,10)]
theorem pull1 : pull seg1 w0 = w1 := by decide +kernel

def w2 : Form := [(1074,true),(1026,true),(1073,false),(1025,false),(1106,true),(1122,true),(1105,false),(1121,false),(562,false),(514,false),(561,true),(513,true),(594,false),(610,false),(593,true),(609,true)]
def seg2 : List Move := [(0,4),(4,5),(1,0),(5,1)]
theorem pull2 : pull seg2 w1 = w2 := by decide +kernel

def w3 : Form := [(18,true),(66,false),(17,false),(65,true)]
def seg3 : List Move := [(10,6),(9,10),(6,5),(5,9)]
theorem pull3 : pull seg3 w2 = w3 := by decide +kernel

def w4 : Form := [(0,true),(48,false),(80,false),(96,false)]
def seg4 : List Move := [(1,5),(0,1),(5,4),(4,0)]
theorem pull4 : pull seg4 w3 = w4 := by decide +kernel

def w5 : Form := [(1040,false),(528,true),(1056,false),(544,true)]
def seg5 : List Move := [(9,5),(5,6),(10,9),(6,10)]
theorem pull5 : pull seg5 w4 = w5 := by decide +kernel

def w6 : Form := [(1026,false),(1025,true),(514,true),(513,false)]
def seg6 : List Move := [(0,4),(4,5),(1,0),(5,1)]
theorem pull6 : pull seg6 w5 = w6 := by decide +kernel

def w7 : Form := [(34,false),(66,false),(33,true),(65,true)]
def seg7 : List Move := [(10,6),(9,10),(6,5),(5,9)]
theorem pull7 : pull seg7 w6 = w7 := by decide +kernel

def w8 : Form := [(48,false),(0,false),(80,false),(96,false)]
def seg8 : List Move := [(1,5),(0,1),(5,4),(4,0)]
theorem pull8 : pull seg8 w7 = w8 := by decide +kernel

def w9 : Form := [(1040,false),(528,true),(1088,true),(576,false)]
def seg9 : List Move := [(9,5),(5,6),(10,9),(6,10)]
theorem pull9 : pull seg9 w8 = w9 := by decide +kernel

def w10 : Form := [(1026,true),(1074,false),(1025,false),(1073,true),(514,false),(562,true),(513,true),(561,false),(1106,false),(1122,false),(1105,true),(1121,true),(594,true),(610,true),(593,false),(609,false)]
def seg10 : List Move := [(0,4),(4,5),(1,0),(5,1)]
theorem pull10 : pull seg10 w9 = w10 := by decide +kernel

def w11 : Form := [(34,false),(18,false),(33,true),(17,true)]
def seg11 : List Move := [(10,6),(9,10),(6,5),(5,9)]
theorem pull11 : pull seg11 w10 = w11 := by decide +kernel

def w12 : Form := [(0,true)]
def seg12 : List Move := [(1,5),(0,1),(5,4),(4,0)]
theorem pull12 : pull seg12 w11 = w12 := by decide +kernel

theorem full : path ++ path ++ path = (seg12++seg11++seg10++seg9++seg8++seg7++seg6++seg5++seg4++seg3++seg2++seg1) := by decide +kernel
theorem all_steps : pull (path ++ path ++ path) w0 = [(0,true)] := by
  rw [full]
  simp only [pull_app,pull1,pull2,pull3,pull4,pull5,pull6,pull7,pull8,pull9,pull10,pull11,pull12]
  rfl

theorem detect (x : V) : cube path x 0 = -x 0 := by
  have h := dot_pull (path++path++path) w0 x
  rw [all_steps,spin_app,spin_app] at h
  change (-x 0) + Tri.z = (cube path x 0) + Tri.z at h
  have iz (a : Tri) : a + Tri.z = a := by cases a <;> rfl
  rw [iz,iz] at h
  exact h.symm

theorem detected : ¬ H path [] := by
  intro eq
  let y : V := fun _ => Tri.p
  have e := detect y
  rw [invariant eq] at e
  exact (by decide : Tri.p ≠ -Tri.p) e

theorem obstruction :
    path.length = 16 ∧ play start path = some start ∧
    (∀ i ∈ start, ∀ j ∈ start, i < j → turns i j path = 0) ∧ ¬ H path [] :=
  ⟨size_witness.2.1,legal_closed,fun _ hi _ hj h => winding_zero hi hj h,detected⟩

#print axioms all_steps
#print axioms obstruction
end FourByFour.Spin
