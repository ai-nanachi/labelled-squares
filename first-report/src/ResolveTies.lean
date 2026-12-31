/- No approximation constant is needed. Replace horizontal
   coordinates by the ranks of (abscissa, label), preserving every
   strict comparison in both coordinates. -/
import Sweep

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Crossing
open Statement
variable {n : ℕ} {p q r : Frame n} {i j : Fin n}

open Dir

def earlier (p : Frame n) (i j : Fin n) :=
  (p i).re < (p j).re ∨ (p i).re = (p j).re ∧ i<j
theorem earlier.trans (h : earlier p i j) {k : Fin n} (g : earlier p j k) : earlier p i k := by
  rcases h with x|⟨x,a⟩ <;> rcases g with y|⟨y,b⟩
  · exact .inl (x.trans y)
  · exact .inl (x.trans_eq y)
  · exact .inl (x.symm ▸ y)
  · exact .inr ⟨x.trans y,a.trans b⟩

open scoped Classical in
def prev (p : Frame n) (i : Fin n) := Finset.univ.filter fun j => earlier p j i
theorem enters : i∈prev p j ↔ earlier p i j := by simp [prev]

def resolve (p : Frame n) : Frame n := fun i => ⟨(prev p i).card,(p i).im⟩
theorem earlier.lt (h : earlier p i j) : (resolve p i).re < (resolve p j).re := by
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (show prev p i ⊆ prev p j from
    fun _ g => enters.mpr ((enters.mp g).trans h))).mpr
  exact ⟨i,enters.mpr h,by simp [enters,earlier]⟩

theorem resolved (p : Frame n) : Reg (resolve p) := by
  intro a b e
  rcases lt_trichotomy (p a).re (p b).re with h|h|h
  · exact ((earlier.lt (.inl h : earlier p a b)).ne e).elim
  · rcases lt_trichotomy a b with g|g|g
    · exact ((earlier.lt (.inr ⟨h,g⟩ : earlier p a b)).ne e).elim
    · exact g
    · exact ((earlier.lt (.inr ⟨h.symm,g⟩ : earlier p b a)).ne e.symm).elim
  · exact ((earlier.lt (.inl h : earlier p b a)).ne e.symm).elim

structure Refines (p q : Frame n) : Prop where
  rx : ∀ i j, (p i).re < (p j).re → (q i).re < (q j).re
  ry : ∀ i j, (p i).im < (p j).im → (q i).im < (q j).im

theorem Refines.self (p : Frame n) : Refines p p := ⟨fun _ _ => id,fun _ _ => id⟩

theorem Refines.smooth (h : Refines p q) : Refines p (resolve q) :=
  ⟨fun a b x => earlier.lt (.inl (h.rx a b x) : earlier q a b),h.ry⟩

theorem alternatives (x : Points n) (l : i<j) :
    (x.val i).re < (x.val j).re ∨ (x.val j).re < (x.val i).re ∨
    (x.val i).im < (x.val j).im ∨ (x.val j).im < (x.val i).im := by
  rcases lt_trichotomy (x.val i).re (x.val j).re with a|a|a
  · exact .inl a
  · exact .inr (.inr (lt_or_gt_of_ne (fun b => l.ne (x.property (Complex.ext a b)))))
  · exact .inr (.inl a)

variable {x : Points n}

theorem closeBy (a : Refines x.val p) (b : Refines x.val q) : near p q := by
  intro u v l
  rcases alternatives x l with f|f|f|f
  · exact .inl (.inl ⟨a.rx u v f,b.rx u v f⟩)
  · exact .inl (.inr ⟨a.rx v u f,b.rx v u f⟩)
  · exact .inr (.inl ⟨a.ry u v f,b.ry u v f⟩)
  · exact .inr (.inr ⟨a.ry v u f,b.ry v u f⟩)

theorem cone (a : Refines x.val p) (b : Refines x.val q) (c : Refines x.val r) :
    triangleOK p q r := by
  intro u v l
  rcases alternatives x l with f|f|f|f
  · exact ⟨east,.inl (a.rx u v f),.inl (b.rx u v f),.inl (c.rx u v f)⟩
  · exact ⟨west,.inl (a.rx v u f),.inl (b.rx v u f),.inl (c.rx v u f)⟩
  · exact ⟨north,a.ry u v f,b.ry u v f,c.ry u v f⟩
  · exact ⟨south,a.ry v u f,b.ry v u f,c.ry v u f⟩

theorem regularSegment (a : Refines x.val p) (b : Refines x.val q) : Good p q :=
  fun t => by simpa using across (cone a b b) 0 t

#print axioms resolved
#print axioms regularSegment

end LabelledSquare.Crossing
