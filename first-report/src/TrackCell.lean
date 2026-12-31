/- Every parameter in the cell swept out by a legal move is safe.
   The stronger envelope criterion permits different times per
   coordinate and tile. This is also used for two-dimensional cells. -/
import DirectAngle
import SquareGrid

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Motion
open FourByFour LabelledSquare.Winding

abbrev Sites (n : ℕ) := Fin n → ℕ
variable {n : ℕ}

def digit (x : ℕ) (j : Fin 2) := if j=0 then x%4 else x/4

def layout (p : Sites n) : LabelledSquare.Board n := fun i j => digit (p i) j

def between (a b : ℕ) (t : I) : ℝ := (1-(t:ℝ))*a + (t:ℝ)*b

def boxMap (p q : Sites n) (t : Fin n → Fin 2 → I) : LabelledSquare.Board n :=
  fun i j => between (digit (p i) j) (digit (q i) j) (t i j)

/-- All four endpoint comparisons in one coordinate. The two labels
    can move independently and still be separated by the same slice. -/
def Earlier (a b c d : ℕ) := a < c ∧ a < d ∧ b < c ∧ b < d

def Slices (x u y v : ℕ) := ∃ j : Fin 2,
  Earlier (digit x j) (digit u j) (digit y j) (digit v j) ∨
  Earlier (digit y j) (digit v j) (digit x j) (digit u j)

structure Envelope (p q : Sites n) : Prop where
  lo : ∀ i, p i < 16
  hi : ∀ i, q i < 16
  sep : ∀ i k, i ≠ k → Slices (p i) (q i) (p k) (q k)

theorem digit_le {x : ℕ} (h : x<16) (j : Fin 2) : digit x j≤3 := by
  unfold digit;split <;> omega

theorem between_le {a b k : ℕ} (ha : a ≤ k) (hb : b ≤ k) (t : I) :
    between a b t ≤ (k:ℝ) := by
  have a' : (a:ℝ) ≤ k := by exact_mod_cast ha
  have b' : (b:ℝ) ≤ k := by exact_mod_cast hb
  calc
    between a b t ≤ (1-(t:ℝ))*k + (t:ℝ)*k :=
      add_le_add (mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left b' t.property.1)
    _ = _ := by ring

theorem le_between {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) (t : I) :
    (k:ℝ) ≤ between a b t := by
  have a' : (k:ℝ) ≤ a := by exact_mod_cast ha
  have b' : (k:ℝ) ≤ b := by exact_mod_cast hb
  calc
    (k:ℝ) = (1-(t:ℝ))*k + (t:ℝ)*k := by ring
    _ ≤ between a b t :=
      add_le_add (mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left b' t.property.1)

theorem Earlier.gap {a b c d : ℕ} (e : Earlier a b c d) (hc : c≤3) (s t : I) :
    Gap (between a b s) (between c d t) := by
  let k := max a b
  have h : k+1≤c ∧ k+1≤d ∧ k≤2 := by unfold Earlier at e; unfold k; omega
  refine ⟨k,?_,between_le (le_max_left a b) (le_max_right a b) s,?_⟩
  · rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with f|f|f <;> simp [f]
  · simpa only [Nat.cast_add,Nat.cast_one] using le_between h.1 h.2.1 t

theorem Envelope.grid {p q : Sites n} (h : Envelope p q) (t : Fin n → Fin 2 → I) :
    Grid (boxMap p q t) := by
  constructor
  · intro i j
    have lo := le_between (Nat.zero_le (digit (p i) j)) (Nat.zero_le (digit (q i) j)) (t i j)
    have hi := between_le (digit_le (h.lo i) j) (digit_le (h.hi i) j) (t i j)
    exact ⟨by simpa [boxMap] using lo, by simpa [boxMap] using hi⟩
  · intro i k ne
    apply (disjoint_iff _ _).mpr
    obtain ⟨j,g⟩ := h.sep i k ne
    refine ⟨j,?_⟩
    rcases g with a|a
    · exact Or.inl (a.gap (digit_le (h.lo k) j) _ _)
    · exact Or.inr (a.gap (digit_le (h.lo i) j) _ _)

theorem single_slices {x y a b : ℕ} (adj : adjacent a b=true) (ne : x≠y)
    (bx : x≠b) (by' : y≠b) : Slices x (jump (a,b) x) y (jump (a,b) y) := by
  have f := common_side adj ne bx by'
  have g : jump (a,b) x=x ∨ jump (a,b) y=y := by
    simp only [jump,beq_iff_eq]; split_ifs <;> omega
  rcases f with f|f|f|f
  · refine ⟨0,Or.inr ?_⟩
    simp [digit,Earlier]; omega
  · refine ⟨0,Or.inl ?_⟩
    simp [digit,Earlier]; omega
  · refine ⟨1,Or.inr ?_⟩
    simp [digit,Earlier]; omega
  · refine ⟨1,Or.inl ?_⟩
    simp [digit,Earlier]; omega

/-- Relations to a labelled list, without assuming its internal order is
    sorted by sites. The endpoint proof uses the original list order. -/
structure OnBoard (p : Sites n) (s : FourByFour.Board) : Prop where
  bound : ∀ i, p i < 16
  mem : ∀ i, p i ∈ s
  inj : Function.Injective p

def after (p : Sites n) (m : Move) : Sites n := fun i => jump m (p i)
variable {s t : FourByFour.Board} {p q : Sites n} {a b : ℕ}

theorem OnBoard.next (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) :
    OnBoard (after p (a,b)) (s.map (jump (a,b))) := by
  constructor
  · intro i
    have l := h.bound i
    simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at adj
    change (if p i == a then b else p i)<16
    split <;> omega
  · exact fun i => List.mem_map_of_mem (h.mem i)
  · intro i j e
    by_contra ne
    exact jump_inj (a:=a) (b:=b) (h.inj.ne ne) (fun f => hb (f ▸ h.mem i)) (fun f => hb (f ▸ h.mem j)) e

theorem OnBoard.edge (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) :
    Envelope p (after p (a,b)) :=
  ⟨h.bound,(h.next adj hb).bound,
    fun i j ne => single_slices adj (h.inj.ne ne)
      (fun f => hb (f ▸ h.mem i)) (fun f => hb (f ▸ h.mem j))⟩

theorem OnBoard.grid (h : OnBoard p s) : Grid (layout p) := by
  have e : Envelope p p := by
    refine ⟨h.bound,h.bound,fun i j ne => ?_⟩
    have u := h.inj.ne ne
    by_cases c : p i%4=p j%4
    · refine ⟨1,?_⟩
      simp [digit,Earlier];omega
    · refine ⟨0,?_⟩
      simp [digit,Earlier];omega
  have eq : boxMap p p (fun _ _ => 0) = layout p := by
    funext i j; simp [boxMap,between,layout]
  exact eq ▸ e.grid (fun _ _ => 0)

#print axioms Envelope.grid
#print axioms OnBoard.edge
end LabelledSquare.Motion
