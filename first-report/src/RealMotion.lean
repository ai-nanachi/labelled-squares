/- Realization of legal labelled slide words inside the SAME grid and
   square spaces as SquareGrid. The plane path is the difference of two
   actual centres, not an arbitrary representative of its winding class. -/
import TrackCell

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Motion
open FourByFour LabelledSquare.Winding

variable {n : ℕ}

def over (p : Sites n) (w : List Move) : Sites n := fun i => trace (p i) w

def straight (p q : Sites n) : Path (layout p) (layout q) where
  toFun := fun r => boxMap p q (fun _ _ => r)
  continuous_toFun := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    unfold boxMap between; fun_prop
  source' := by funext i j; simp [boxMap,between,layout]
  target' := by funext i j; simp [boxMap,between,layout]

/-- Each step is linear in time. All labels share the same clock. -/
def motion (p : Sites n) : (w : List Move) → Path (layout p) (layout (over p w))
  | [] => Path.refl _
  | m::w => (straight p (after p m)).trans (motion (after p m) w)

variable {s t : FourByFour.Board} {p : Sites n} {w : List Move}

theorem stays (h : OnBoard p s) (leg : play s w = some t) (r : I) :
    Grid (motion p w r) := by
  induction w generalizing s p r with
  | nil => exact h.grid
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,_,hb,rest⟩ := legal_cons leg
    change Grid (((straight p (after p (a,b))).trans (motion (after p (a,b)) w)) r)
    rw [Path.trans_apply]
    split
    · have d (u : I) : Grid (straight p (after p (a,b)) u) := (h.edge adj hb).grid (fun _ _ => u)
      exact d _
    · exact ih (h.next adj hb) rest _

theorem physical (h : OnBoard p s) (leg : play s w = some t) (r : I) :
    Tiles (motion p w r) :=
  (actual _).mpr (stays h leg r).space

theorem returns (h : OnBoard p s) (leg : play s w = some s) : over p w=p :=
  funext fun i => baseFixed leg (h.mem i)

def home (h : OnBoard p s) : DF n := ⟨layout p,h.grid⟩

def gridLoop (h : OnBoard p s) (leg : play s w = some s) : Path (home h) (home h) where
  toFun r := ⟨motion p w r,stays h leg r⟩
  continuous_toFun := (motion p w).continuous.subtype_mk _
  source' := Subtype.ext (motion p w).source
  target' := Subtype.ext ((motion p w).target.trans (congrArg layout (returns h leg)))

def sep (i j : Fin n) (b : LabelledSquare.Board n) : ℂ :=
  ⟨centre (b i) 0 - centre (b j) 0,centre (b i) 1 - centre (b j) 1⟩

def planarSep (i j : Fin n) (b : Plane n) : ℂ :=
  ⟨b.val i 0 - b.val j 0, b.val i 1 - b.val j 1⟩

theorem tracks_centres (i j : Fin n) (b : DF n) :
    planarSep i j (gridCentres n b) = sep i j b.val := rfl

theorem relative_site (p : Sites n) (i j : Fin n) :
    sep i j (layout p) = delta (p i) (p j) := by
  apply Complex.ext <;> simp [sep,centre,layout,digit,delta]

theorem relative_edge (p q : Sites n) (i j : Fin n) (r : I) :
    sep i j (straight p q r) =
      line (delta (p i) (p j)) (delta (q i) (q j)) r := by
  change sep i j (boxMap p q (fun _ _ => r)) = _
  apply Complex.ext
  · rw [line_re]; simp [sep,centre,boxMap,between,digit,delta];ring
  · rw [line_im]; simp [sep,centre,boxMap,between,digit,delta];ring

theorem relative_walk (p : Sites n) (i j : Fin n) (w : List Move) (r : I) :
    sep i j (motion p w r) = polygon (p i) (p j) w r := by
  induction w generalizing p r with
  | nil => exact relative_site p i j
  | cons m w ih =>
    change sep i j (((straight p (after p m)).trans (motion (after p m) w)) r) =
      ((line (delta (p i) (p j)) (delta (jump m (p i)) (jump m (p j)))).trans
        (polygon (jump m (p i)) (jump m (p j)) w)) r
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact relative_edge _ _ _ _ _
    · exact ih (after p m) _

theorem relative_loop (h : OnBoard p s) (leg : play s w=some s) (i j : Fin n) (r : I) :
    planarSep i j (gridCentres n (gridLoop h leg r)) =
      loop leg (h.mem i) (h.mem j) r :=
  relative_walk p i j w r

/-- Pairwise winding defined only by a continuous argument lift of the
    actual ordered centres. No mention of a move or discrete count. -/
def Count {b : DF n} (γ : Path b b) (i j : Fin n) (k : ℤ) :=
  let f := fun r => planarSep i j (gridCentres n (γ r))
  let θ := phase (planarSep i j (gridCentres n b))
  ∃ a : Path θ (θ + period k), ∀ r, f r ≠ 0 ∧ (a r : Real.Angle) = ((f r).arg : Real.Angle)

theorem real_count (h : OnBoard p s) (leg : play s w=some s)
    (i j : Fin n) (ne : i≠j) (k : ℤ) :
    Count (gridLoop h leg) i j k ↔ k=turns (p i) (p j) w := by
  rw [← winding_iff leg (h.mem i) (h.mem j) (h.inj.ne ne) k]
  have e : planarSep i j (gridCentres n (home h)) = delta (p i) (p j) :=
    relative_site p i j
  dsimp only [Count]
  rw [e]
  unfold Lift
  apply exists_congr; intro a
  apply forall_congr'; intro r
  rw [relative_loop h leg i j r]

#print axioms physical
#print axioms real_count
end LabelledSquare.Motion
