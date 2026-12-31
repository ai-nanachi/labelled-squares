import EightSlides
import OneSite

/-!
# All initial boards

A board is just a list of thirteen distinct sites below 16, in label
order. A move names two *sites*, not two labels. In "CanSlide" and
"Run" below we use a mathematical relation rather than the executable
move test used by the proof.

The minimum ranges over words whose actual class in the singular
homology of SF is nonzero and is sent to zero by the inclusion.
-/

noncomputable section
open CategoryTheory
open FourByFour FourByFour.Compression FourByFour.Schedule
open LabelledSquare hiding SF Board
open LabelledSquare.Reading LabelledSquare.Motion LabelledSquare.Projection
namespace FourByFourQuestion.Starts

/-- Sites are numbered 4y+x. Every entry is a label's current site. -/
abbrev Position := List ℕ

def OneStep (a b : ℕ) : Prop :=
  a < 16 ∧ b < 16 ∧
  ((a/4 = b/4 ∧ (a+1 = b ∨ b+1 = a)) ∨ a+4 = b ∨ b+4 = a)

def CanSlide (s : Position) (a b : ℕ) : Prop :=
  OneStep a b ∧ a ∈ s ∧ b ∉ s

/-- All other labels stay in place. An empty word leaves the board as is. -/
def Run (s : Position) : List (ℕ × ℕ) → Position → Prop
  | [], t => s = t
  | (a,b) :: w, t =>
    CanSlide s a b ∧ Run (s.map (fun x => if x = a then b else x)) w t

theorem run_iff (s t : Position) (w : List Move) :
    Run s w t ↔ play s w = some t := by
  induction w generalizing s with
  | nil => simp only [Run, play, Option.some.injEq]
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    have chk : (adjacent a b && s.contains a && !(s.contains b)) = true ↔
        CanSlide s a b := by
      simp [CanSlide, OneStep, adjacent, and_assoc, or_assoc]
    have mv : jump (a,b) = (fun x => if x = a then b else x) := by
      funext x
      simp [jump]
    rw [Run, play, mv, ih]
    split
    · rename_i h
      exact and_iff_right (chk.mp h)
    · rename_i h
      simp [mt chk.mpr h]

def origin (s : Position) (size : s.length = 13) (distinct : s.Nodup)
    (inside : ∀ a ∈ s, a < 16) : Origin 13 :=
  ⟨s, ⟨distinct,inside⟩, size⟩

def pathClass (o : Origin 13) {w : List Move} (h : Run o.home w o.home) :
    H₁ ℤ (SF 13) :=
  wordClass (onBoard o.good o.size) ((run_iff _ _ _).mp h)

theorem pathClass_eq (o : Origin 13) {w : List Move} (h : Run o.home w o.home) :
    pathClass o h = shiftH ℤ 13 (liftClass o ((run_iff _ _ _).mp h) (1:ℤ)) := by
  unfold pathClass wordClass liftClass intoSquares
  rw [Functor.map_comp]
  rfl

def Attainable (o : Origin 13) (k : ℕ) : Prop :=
  ∃ (w : List (ℕ × ℕ)) (e : Run o.home w o.home),
    w.length = k ∧ pathClass o e ≠ 0 ∧ onH₁ ℤ 13 (pathClass o e) = 0

theorem attainable_iff (o : Origin 13) (k : ℕ) :
    Attainable o k ↔ NonzeroKernel o k := by
  have eq (w : List Move) (e : Run o.home w o.home) :
      pathClass o e ≠ 0 ∧ onH₁ ℤ 13 (pathClass o e) = 0 ↔
      liftClass o ((run_iff _ _ _).mp e) (1:ℤ) ≠ 0 ∧
      centreH 13 (liftClass o ((run_iff _ _ _).mp e) (1:ℤ)) = 0 := by
    let c : AnyGroup.X 13 ℤ := liftClass o ((run_iff _ _ _).mp e) (1:ℤ)
    rw [pathClass_eq]
    refine and_congr ?_ ?_
    · exact not_congr ((shiftH ℤ 13).map_eq_zero_iff)
    · exact iff_of_eq (congrArg (· = 0) (square ℤ 13 c))
  constructor
  · rintro ⟨w,e,n,x⟩
    exact ⟨w,(run_iff _ _ _).mp e,n,(eq w e).mp x⟩
  · rintro ⟨w,e,n,x⟩
    exact ⟨w,(run_iff _ _ _).mpr e,n,(eq w _).mpr x⟩

/-- The vacancies, in increasing order. -/
def holes (s : Position) : List ℕ :=
  (List.range 16).filter (fun a => decide (a ∉ s))

def axisGap (x y : ℕ) : ℕ := max x y - min x y

/-- Sum of Manhattan distances to the five sites of a cross.
Subtracting one in ℕ truncates at zero. -/
def sumToCross (v : List ℕ) (b : ℕ) : ℕ :=
  (v.map (fun x => axisGap (x%4) (b%4) + axisGap (x/4) (b/4) - 1)).sum

def distance (v : List ℕ) : ℕ :=
  if v ∈ [[0,1,4],[2,3,7],[8,12,13],[11,14,15]] then 2
  else min (min (sumToCross v 5) (sumToCross v 6))
           (min (sumToCross v 9) (sumToCross v 10))

/-- Exactly the sixteen images of the triples {0,1,3} and {0,3,5}. -/
def saving (v : List ℕ) : Bool :=
  [[0,1,3],[0,2,3],[0,3,5],[0,3,6],
   [0,4,12],[0,8,12],[0,5,12],[0,9,12],
   [3,7,15],[3,11,15],[3,6,15],[3,10,15],
   [12,13,15],[12,14,15],[9,12,15],[10,12,15]].contains v

def minimum (v : List ℕ) : ℕ :=
  8 + 2 * distance v - (if saving v then 2 else 0)

theorem holes_eq (s : Position) : holes s = Schedule.gaps s := by
  simp [holes, Schedule.gaps]

theorem distance_eq (v : List ℕ) : distance v = cost v := by
  have h (b : ℕ) : sumToCross v b = toStar v b := by
    unfold sumToCross toStar
    congr 2
    funext x
    unfold axisGap street
    omega
  simp [distance, cost, tips, h]

theorem saving_eq (o : Origin 13) :
    saving (Schedule.gaps o.home) = shortSide (Schedule.gaps o.home) := by
  have h : triples.all (fun v => saving v == shortSide v) = true := by
    decide +kernel
  exact eq_of_beq (List.all_eq_true.mp h _ (holes_count o))

theorem formula_eq (o : Origin 13) :
    minimum (holes o.home) = slideNumber (Schedule.gaps o.home) := by
  unfold minimum
  rw [holes_eq, distance_eq, saving_eq, ← side_saving o, Nat.add_sub_cancel]

/-- The starting list has exactly the three advertised hypotheses.
There is no prescribed arrangement of its labels or its vacancies. -/
theorem every_start (s : Position) (size : s.length = 13) (distinct : s.Nodup)
    (inside : ∀ a ∈ s, a < 16) :
    IsLeast {k | Attainable (origin s size distinct inside) k} (minimum (holes s)) := by
  let o := origin s size distinct inside
  have same : {k | Attainable o k} = {k | NonzeroKernel o k} :=
    Set.ext fun k => attainable_iff o k
  change IsLeast {k | Attainable o k} (minimum (holes o.home))
  rw [same, formula_eq]
  exact closed_formula o

/-- The distance in the displayed formula is itself an exact minimum. -/
theorem to_eight (o : Origin 13) :
    IsLeast {k : ℕ | ∃ (r : Origin 13) (p : List (ℕ × ℕ)),
      Run o.home p r.home ∧ p.length = k ∧ Attainable r 8}
      (distance (holes o.home)) := by
  simp only [holes_eq, distance_eq, run_iff, attainable_iff]
  exact access_distance o

theorem worst_triples (o : Origin 13) :
    IsLeast {k | Attainable o k} 18 ↔
      holes o.home ∈ [[0,3,12],[0,3,15],[0,12,15],[3,12,15]] := by
  simp only [holes_eq, attainable_iff]
  exact corners_only o

/-- Eighteen suffices for every board and no smaller uniform bound does. -/
theorem worst_case :
    IsLeast {bound : ℕ | ∀ o : Origin 13, ∃ k ≤ bound, Attainable o k} 18 := by
  refine ⟨?_, ?_⟩
  · intro o
    obtain ⟨k,h,w⟩ := worst.1 o
    exact ⟨k,h,(attainable_iff o k).mpr w⟩
  · intro b hb
    apply worst.2
    intro o
    obtain ⟨k,h,w⟩ := hb o
    exact ⟨k,h,(attainable_iff o k).mp w⟩

#print axioms run_iff
#print axioms pathClass_eq
#print axioms attainable_iff
#print axioms distance_eq
#print axioms saving_eq
#print axioms every_start
#print axioms to_eight
#print axioms worst_triples
#print axioms worst_case
end FourByFourQuestion.Starts
