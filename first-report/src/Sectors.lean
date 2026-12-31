/- Each collision diagonal has four convex sectors. On a vertical tie
   the two horizontal sectors both use increasing label height. -/
import ChainValue
import Thirteen

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
abbrev Frame (n : ℕ) := Fin n → ℂ

def mix (u v : ℝ) (t : I) := (1-(t:ℝ))*u+(t:ℝ)*v
def line (p q : Frame n) (t : I) : Frame n := fun k =>
  ⟨mix (p k).re (q k).re t,mix (p k).im (q k).im t⟩

variable {p q r : Frame n} {i j : Fin n}

@[simp] theorem left (p q : Frame n) : line p q 0=p := by
  funext k; apply Complex.ext <;> simp [line,mix]
@[simp] theorem right (p q : Frame n) : line p q 1=q := by
  funext k; apply Complex.ext <;> simp [line,mix]
@[simp] theorem still (p : Frame n) (t : I) : line p p t=p := by
  funext k; apply Complex.ext <;> simp only [line,mix] <;> ring

theorem line_cont {X : Type} [TopologicalSpace X] {a b : X → Frame n} {t : X → I}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun u => line (a u) (b u) (t u)) := by
  apply continuous_pi
  intro i
  simp only [line,Complex.mk_eq_add_mul_I,mix]
  fun_prop

theorem mix_lt {a b c d : ℝ} (ha : a < b) (hc : c < d) (t : I) :
    mix a c t < mix b d t := by
  unfold mix
  rcases t.property.1.eq_or_lt with e|e
  · simp [← e,ha]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le
      (sub_nonneg.mpr t.property.2)) (mul_lt_mul_of_pos_left hc e)

def prefer (a b u v : ℝ) := a < b ∨ a=b ∧ u<v

theorem prefer_mix {a b c d u v w z : ℝ} (h : prefer a b u v) (h' : prefer c d w z)
    (t : I) : prefer (mix a c t) (mix b d t) (mix u w t) (mix v z t) := by
  rcases t.property.1.eq_or_lt with e|e
  · simpa [mix,← e] using h
  rcases t.property.2.eq_or_lt with f|f
  · simpa [mix,f] using h'
  rcases h with h|⟨rfl,h⟩ <;> rcases h' with k|⟨rfl,k⟩
  · exact Or.inl (mix_lt h k t)
  · exact Or.inl (add_lt_add_left (mul_lt_mul_of_pos_left h (sub_pos.mpr f)) _)
  · exact Or.inl (add_lt_add_right (mul_lt_mul_of_pos_left k e) _)
  · exact Or.inr ⟨rfl,mix_lt h k t⟩

inductive Dir | east | west | north | south
open Dir

def ok (d : Dir) (p : Frame n) (i j : Fin n) : Prop :=
  match d with
  | east => prefer (p i).re (p j).re (p i).im (p j).im
  | west => prefer (p j).re (p i).re (p i).im (p j).im
  | north => (p i).im < (p j).im
  | south => (p j).im < (p i).im

theorem ok.mix {d : Dir} (x : ok d p i j) (y : ok d q i j) (t : I) :
    ok d (line p q t) i j := by
  cases d
  · exact prefer_mix x y t
  · exact prefer_mix x y t
  · exact mix_lt x y t
  · exact mix_lt x y t

theorem ok.different {d : Dir} (x : ok d p i j) : p i≠p j := by
  intro e
  cases d <;> simp [ok,prefer,e] at x

theorem no_collision (h : ∀ i j, i<j → ∃ d, ok d p i j) : Function.Injective p := by
  intro a b eq
  rcases lt_trichotomy a b with t|t|t
  · obtain ⟨d,g⟩ := h a b t
    exact (g.different eq).elim
  · exact t
  · obtain ⟨d,g⟩ := h b a t
    exact (g.different eq.symm).elim

def inside (p q r : Frame n) (i j : Fin n) :=
  ∃ d, ok d p i j ∧ ok d q i j ∧ ok d r i j

def triangleOK (p q r : Frame n) := ∀ i j, i<j → inside p q r i j

theorem across (h : triangleOK p q r) (s t : I) :
    Function.Injective (line p (line q r s) t) := by
  apply no_collision
  intro i j lo
  obtain ⟨d,a,b,c⟩ := h i j lo
  exact ⟨d,a.mix (b.mix c s) t⟩

#print axioms across

end LabelledSquare.Crossing
