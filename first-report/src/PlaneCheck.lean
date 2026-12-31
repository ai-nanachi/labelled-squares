/- A direct test for nullhomotopy of a labelled slide loop after taking
   centres. A certified strict comparison is shared by all time intervals
   of a pair. The single anchor array works for all pairs simultaneously. -/
import RealMotion
import Chamber

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Motion
open FourByFour LabelledSquare.Winding

variable {n : ℕ} {s : FourByFour.Board} {p : Sites n} {w : List Move}

/-- A list of legal slides gives exactly the centre path induced by
    the continuous map in the singular-homology comparison. -/
def pointLoop (h : OnBoard p s) (leg : play s w=some s) :
    Path (gridCentres n (home h)) (gridCentres n (home h)) :=
  (gridLoop h leg).map (gridCentres n).hom.continuous

def weak (d : Fin 2) (x y : ℕ) : List Move → Bool
  | [] => decide (digit x d ≤ digit y d)
  | m::w => decide (digit x d ≤ digit y d) && weak d (jump m x) (jump m y) w

theorem linear_le {a b c e : ℕ} (h : a ≤ c) (g : b ≤ e) (t : I) :
    between a b t ≤ between c e t := by
  unfold between
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast g) t.property.1)

theorem first_le {d : Fin 2} {x y : ℕ} (h : weak d x y w=true) :
    digit x d ≤ digit y d := by
  cases w <;> simp only [weak,Bool.and_eq_true,decide_eq_true_eq] at h
  · exact h
  · exact h.1

theorem weak_le {d : Fin 2} {i j : Fin n} (h : weak d (p i) (p j) w=true) (r : I) :
    motion p w r i d ≤ motion p w r j d := by
  induction w generalizing p r with
  | nil =>
    change ((digit (p i) d:ℕ):ℝ) ≤ ((digit (p j) d:ℕ):ℝ)
    exact_mod_cast first_le h
  | cons m w ih =>
    simp only [weak,Bool.and_eq_true,decide_eq_true_eq] at h
    have l (u : I) : straight p (after p m) u i d ≤ straight p (after p m) u j d :=
      linear_le h.1 (first_le h.2) u
    change ((straight p (after p m)).trans (motion (after p m) w)) r i d ≤
      ((straight p (after p m)).trans (motion (after p m) w)) r j d
    rw [Path.trans_apply]
    split
    · exact l _
    · exact ih (p:=after p m) h.2 _

abbrev ACode := ℕ → Fin 2 → ℕ

def certified (a : ACode) (w : List Move) (x y : ℕ) (d : Fin 2) :=
  decide (a x d < a y d) && weak d x y w

def pass (a : ACode) (w : List Move) (x y : ℕ) :=
  (certified a w x y 0 || certified a w x y 1) ||
  (certified a w y x 0 || certified a w y x 1)

def anchor (a : ACode) (p : Sites n) : LabelledSquare.Board n := fun i d => a (p i) d

theorem before {a : ACode} (h : OnBoard p s) (leg : play s w=some s)
    {i j : Fin n} {d : Fin 2} (e : certified a w (p i) (p j) d=true) :
    Chamber.Before (anchor a p) (pointLoop h leg) i j := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at e
  refine ⟨d,?_,fun r => ?_⟩
  · unfold anchor;exact_mod_cast e.1
  · change motion p w r i d + 1/2 ≤ motion p w r j d + 1/2
    exact add_le_add (weak_le (p:=p) (i:=i) (j:=j) e.2 r) le_rfl

theorem chamber {a : ACode} (h : OnBoard p s) (leg : play s w=some s)
    (ok : ∀ i j, i≠j → pass a w (p i) (p j)=true) :
    Chamber.Compatible (anchor a p) (pointLoop h leg) := by
  intro i j ne
  have e := ok i j ne
  simp only [pass,Bool.or_eq_true] at e
  rcases e with (g|g)|(g|g)
  · exact Or.inl (before h leg g)
  · exact Or.inl (before h leg g)
  · exact Or.inr (before h leg g)
  · exact Or.inr (before h leg g)

theorem contract_pairs {a : ACode} (h : OnBoard p s) (leg : play s w=some s)
    (sorted : s.Pairwise (· < ·))
    (ok : (pairs s).all (fun e => pass a w e.1 e.2)=true) :
    (pointLoop h leg).Homotopic (Path.refl _) := by
  apply Chamber.contract (a:=anchor a p)
  apply chamber
  intro i j ne
  rcases lt_or_gt_of_ne (h.inj.ne ne) with g|g
  · exact List.all_eq_true.mp ok _ (includesPair sorted (h.mem i) (h.mem j) g)
  · have e : pass a w (p j) (p i)=true :=
      List.all_eq_true.mp ok _ (includesPair sorted (h.mem j) (h.mem i) g)
    simpa only [pass,Bool.or_comm] using e

#print axioms contract_pairs
end LabelledSquare.Motion
