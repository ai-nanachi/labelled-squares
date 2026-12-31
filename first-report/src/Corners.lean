/- Corners in the labelled grid. Closeness to a fixed point means
   strict distance less than one in each coordinate. Rounding any
   nearby point gives a corner in the same box. -/
import RealMotion
import BoxCost

noncomputable section
namespace LabelledSquare.Corners
open Box
abbrev D (n : ℕ) := Fin n × Fin 2
abbrev V (n : ℕ) := Vtx (D n)
variable {n : ℕ}

def At (p : DF n) (x : V n) :=
  ∀ a, |((x a : ℕ):ℝ) - p.val a.1 a.2| < 1

def num (x : V n) (i : Fin n) := x (i,0)+4*x (i,1)
def list (x : V n) := List.ofFn (num x)
def encoded (b : Motion.Sites n) : V n := fun a => Motion.digit (b a.1) a.2

variable {p : DF n} {x y z : V n} {a b : D n} {i j : Fin n}

theorem At.bound (h : At p x) (d : D n) : x d ≤ 3 := by
  have e := (abs_lt.mp (h d)).2
  have q := (p.property.1 d.1 d.2).2
  have w : (x d:ℝ) < 4 := by linarith
  have k : x d < 4 := by exact_mod_cast w
  omega

theorem At.replace (h : At p x) (g : At p y) (d : D n) :
    At p (put x d (y d)) := by
  intro b
  by_cases e : b=d
  · subst b;rw [at_put];exact g _
  · rw [put,ite_eq_right e];exact h _

theorem At.close (h : At p x) (g : At p y) (d : D n) : x d≤y d+1 := by
  have k := (abs_lt.mp (h d)).2
  have j' := (abs_lt.mp (g d)).1
  have w : (x d : ℝ)<y d + (2:ℝ) := by linarith
  have e : x d<y d+2 := by exact_mod_cast w
  omega

theorem At.two (h : At p x) (g : At p y) (l : At p z) (d : D n) :
    x d=y d ∨ y d=z d ∨ x d=z d := by
  have := h.close g d
  have := h.close l d
  have := g.close l d
  have := g.close h d
  have := l.close h d
  have := l.close g d
  omega

theorem At.num_lt (h : At p x) (i : Fin n) : num x i<16 := by
  unfold num;have := h.bound (i,0);have := h.bound (i,1);omega

theorem At.digits (h : At p x) (g : At p y) (e : num x i=num y j) :
    x (i,0)=y (j,0) ∧ x (i,1)=y (j,1) := by
  have := h.bound (i,0);have := g.bound (j,0)
  unfold num at e;omega

theorem gap_strict {u v : ℝ} {c d : ℕ} (g : Gap u v)
    (hu : |(c:ℝ)-u| < 1) (hv : |(d:ℝ)-v| < 1) : c<d := by
  obtain ⟨k,h,a,b⟩ := g
  have c' := (abs_lt.mp hu).2
  have d' := (abs_lt.mp hv).1
  rcases h with e|e|e
  · have z : (c:ℝ)<1 := by linarith
    have w : (0:ℝ)<d := by linarith
    norm_cast at z w;omega
  · have z : (c:ℝ)<2 := by linarith
    have w : (1:ℝ)<d := by linarith
    norm_cast at z w;omega
  · have z : (c:ℝ)<3 := by linarith
    have w : (2:ℝ)<d := by linarith
    norm_cast at z w;omega

/-- Even two different corners cannot assign the same site to
    different labels. This property is used to commute disjoint edges. -/
theorem At.different (h : At p x) (g : At p y) (ne : i≠j) : num x i≠num y j := by
  intro e
  obtain ⟨a,b⟩ := h.digits g e
  obtain ⟨d,k⟩ := (disjoint_iff _ _).mp (p.property.2 i j ne)
  have v : x (i,d)=y (j,d) := by
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> assumption
  rcases k with l|l
  · exact (gap_strict l (h (i,d)) (g (j,d))).ne v
  · exact (gap_strict l (g (j,d)) (h (i,d))).ne v.symm

theorem off_num (h : Off a x y) (ne : i≠a.1) : num x i=num y i := by
  unfold num
  rw [h (i,0) (fun e => ne (congrArg Prod.fst e)),h (i,1) (fun e => ne (congrArg Prod.fst e))]

theorem num_encoded (v : Motion.Sites n) : num (encoded v)=v := by
  funext k
  simp [num,encoded,Motion.digit]
  omega

theorem At.axis_step (h : At p x) (g : At p y) (d : Off a x y) (ne : x≠y) :
    FourByFour.adjacent (num x a.1) (num y a.1) = true := by
  have k := h.close g a; have l := g.close h a
  have q : x a≠y a := fun e => ne (d.eq e)
  obtain ⟨i,b⟩ := a
  have := h.bound (i,0);have := g.bound (i,0)
  simp only [FourByFour.adjacent, h.num_lt, g.num_lt, decide_true,Bool.true_and,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  change x (i,b) ≠ y (i,b) at q
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · have e := d (i,1) (by simp)
    simp only [num];omega
  · have e := d (i,0) (by simp)
    simp only [num];omega

def snapDigit (u : ℝ) : ℕ :=
  if u<1/2 then 0 else if u<3/2 then 1 else if u<5/2 then 2 else 3

def nearest (p : DF n) : V n := fun d => snapDigit (p.val d.1 d.2)

theorem snap_error {u : ℝ} (h : 0 ≤ u ∧ u≤3) : |(snapDigit u:ℝ)-u|≤1/2 := by
  rw [abs_le]; unfold snapDigit
  split_ifs <;> norm_num <;> constructor <;> linarith

theorem near {q : DF n} (e : dist p q < 1/2) : At p (nearest q) := by
  intro a
  have k : dist (p.val a.1 a.2) (q.val a.1 a.2) ≤ dist p q :=
    (dist_le_pi_dist _ _ _).trans (dist_le_pi_dist _ _ _)
  rw [Real.dist_eq] at k
  have g := abs_lt.mp (k.trans_lt e)
  have h := abs_le.mp (snap_error (q.property.1 a.1 a.2))
  change |(snapDigit (q.val a.1 a.2):ℝ) - p.val a.1 a.2| < 1
  rw [abs_lt]; constructor <;> linarith

theorem self (p : DF n) : At p (nearest p) := near (by rw [dist_self];norm_num)

theorem nearest_layout {s : FourByFour.Board} {v : Motion.Sites n} (h : Motion.OnBoard v s) :
    nearest (Motion.home h) = encoded v := by
  funext a
  change snapDigit (Motion.digit (v a.1) a.2:ℝ) = Motion.digit (v a.1) a.2
  have e := Motion.digit_le (h.bound a.1) a.2
  generalize Motion.digit (v a.1) a.2 = k at *
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [snapDigit]

#print axioms At.different
#print axioms near
end LabelledSquare.Corners
