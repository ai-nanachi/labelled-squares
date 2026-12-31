import EveryShortest
import SameWord
import RatesByLength
import TwelveTypes

/-!
# Two different quantifiers in the geometric results

This file is a reader's corollary of the supplementary papers A2 and A3.
It uses their unchanged sources, distributed together in twelve-patterns.zip.
A script is a list of moves (source site, destination site).
A position lists sites in label order. A move slides one square one unit.

In "each_shortest" the word is supplied by the reader. In "choose_first"
one may choose the word first, before the size of the smaller squares or
the interval available to their centres is specified.
-/

noncomputable section
open FourByFour FourByFour.Compression FourByFour.Schedule FourByFour.Catalogue
open LabelledSquare.Projection LabelledSquare.Threshold

namespace ReaderGeometry

/-- A nonzero integral class that vanishes when one keeps only the points. -/
def Wanted (o : Origin 13) (w : List (ℕ × ℕ)) : Prop :=
  ∃ e : play o.home w = some o.home,
    liftClass o e (1 : ℤ) ≠ 0 ∧ centreH 13 (liftClass o e (1 : ℤ)) = 0

/-- Compare with all legal words at the given start. -/
def Shortest (o : Origin 13) (w : List (ℕ × ℕ)) : Prop :=
  Wanted o w ∧ ∀ v, Wanted o v → w.length ≤ v.length

theorem direct_minimum (o : Origin 13) (w : List (ℕ × ℕ)) :
    Shortest o w ↔ ShortestWitness o w := by
  constructor
  · rintro ⟨ok,least⟩
    refine ⟨ok, ?_⟩
    intro k hk
    obtain ⟨v,e,len,a,b⟩ := hits_iff.mp hk
    exact len ▸ least v ⟨e,a,b⟩
  · rintro ⟨ok,least⟩
    refine ⟨ok, ?_⟩
    rintro v ⟨e,a,b⟩
    exact least v.length (hits_iff.mpr ⟨v,e,rfl,a,b⟩)

/-- The threshold is attained for each shortest word, including words
for which straight interpolation makes centres collide. The first line keeps the
centres in their original box. The second allows the full physical box. -/
theorem each_shortest {o : Origin 13} {w : List (ℕ × ℕ)}
    (h : Shortest o w) (closed : play o.home w = some o.home)
    (side : ℝ) (positive : 0 < side) (small : side ≤ 1) :
    (Free (inHall (fixed side positive small) o closed) ↔ side ≤ 3/4) ∧
    (Free (inHall (LabelledSquare.Threshold.mobile side positive small) o closed) ↔ side ≤ 4/5) := by
  have yes := LabelledSquare.Pass.every_shortest ((direct_minimum _ _).mp h) closed
  rw [yes, yes]
  simp only [fixed, LabelledSquare.Threshold.mobile]
  constructor <;> constructor <;> intro bound <;> linarith only [bound]

/-- q is a lower bound for straight interpolation. It is independent
of the side a.gap for the unrestricted continuous contraction. -/
theorem choose_first (o : Origin 13) (q : ℝ) (n : ℕ) :
    (∃ (w : List (ℕ × ℕ)) (e : play o.home w = some o.home),
      w.length = n ∧ Wanted o w ∧ Margin o e q ∧
      ∀ a : Window, Free (inHall a o e) ↔ 4 * a.gap ≤ a.hi - a.lo) ↔
    q ≤ 1/2 ∧ n % 2 = 0 ∧
      (if gaps o.home ∈ thinEight ∧ 1/3 < q then 14
       else slideNumber (gaps o.home)) ≤ n := by
  rw [← LabelledSquare.Threshold.simultaneous o q n]
  constructor
  · rintro ⟨w,e,length,⟨_,nz,zero⟩,margin,all⟩
    exact ⟨w,e,length,nz,zero,margin,all⟩
  · rintro ⟨w,e,length,nz,zero,margin,all⟩
    exact ⟨w,e,length,⟨e,nz,zero⟩,margin,all⟩

/-- A shortest word has a unique representative in the twelve-pattern list. -/
theorem unique_pattern {o : Origin 13} {w : List (ℕ × ℕ)} (h : Shortest o w) :
    ∃! p, p ∈ FourByFour.Circuits.patterns ∧ FourByFour.Circuits.Related w p :=
  FourByFour.Circuits.twelve_types ((direct_minimum _ _).mp h)

/-- The counts are by initial vacancy triple and ordered word. A bucket
counts an exact margin. The first is the count of straight-line collisions. -/
theorem word_counts :
    (triples.map numberAt).sum = 13351184 ∧
    FourByFour.RadialCensus.bucket 0 = 46848 ∧
    FourByFour.RadialCensus.bucket (1/3) = 8086992 ∧
    FourByFour.RadialCensus.bucket (1/2) = 5217344 :=
  ⟨grand_total, FourByFour.RadialCensus.histogram⟩

#print axioms direct_minimum
#print axioms each_shortest
#print axioms choose_first
#print axioms unique_pattern
#print axioms word_counts
end ReaderGeometry
