/- The selector does not have to be one-to-one. Every listed
   alternative at a shared entry is checked against every other one. -/
import SharedEnd
import Trim
namespace FourByFour.Fence
open Schedule Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection
variable {p q w : Script} {v : FourByFour.Board} {o : Origin 13}
variable {models : List Script} {b : Bucket}

theorem Bad.zero (x : Bad o w) {i j : Nat}
    (a : i∈o.home) (k : j∈o.home) (d : i≠j) : turns i j w=0 :=
  noTurn o x.loop ((exact_thirteen.2.2.2 _).mpr (.inr x.witness)) a k d

theorem Reason.valid {z : Reason} (u : gaps o.home=v) (good : models.all neutral=true)
    (a : z.test v models p q=true) (x : Bad o (loopAt p q)) : False := by
  cases z with
  | ray i j =>
    subst v
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at a
    obtain ⟨⟨⟨⟨⟨li,lj⟩,ne⟩,hi⟩,hj⟩,nz⟩ := a
    apply nz
    exact x.zero (by simpa [gaps,li] using hi) (by simpa [gaps,lj] using hj) ne
  | short l =>
    have e : Marked (loopAt p q) := ⟨o,x⟩
    obtain ⟨_,h⟩ := e.thin l
    exact (not_lt_of_ge (lower_even h.hits).1) (of_decide_eq_true a)
  | model l ops r n =>
    have e : Marked (loopAt p q) := ⟨o,x⟩
    have y : Marked (if r then undo (thin (loopAt p q) l) else thin (loopAt p q) l) := by
      split
      · obtain ⟨c,h⟩ := e.thin l; exact ⟨c,h.rev⟩
      · exact e.thin l
    obtain ⟨_,h⟩ := (y.roll n).act ops
    exact h.not_neutral (List.all_eq_true.mp good _ (List.contains_iff_mem.mp a))

theorem one_valid {reasons : List Reason}
    (u : gaps o.home=v) (good : models.all neutral=true) (ok : oneRow v models p b reasons=true)
    (k : hasWord q b=true) (x : Bad o (loopAt p q)) : False := by
  induction b generalizing reasons with
  | nil => contradiction
  | cons z b ih =>
    obtain ⟨r,_⟩ := z
    cases reasons with
    | nil => contradiction
    | cons a t =>
      rw [oneRow,Bool.and_eq_true] at ok
      change ((r==q) || hasWord q b)=true at k
      rcases Bool.or_eq_true_iff.mp k with eq|k
      · obtain rfl := eq_of_beq eq
        exact Reason.valid u good ok.1 x
      · exact ih ok.2 k

theorem opposite_loop : undo (loopAt p q)=loopAt q p := by
  simp [loopAt,undo,List.map_reverse,Function.comp_def]

theorem paired (u : gaps o.home=v) (good : models.all neutral=true) (ok : cert v models b=true)
    (a : hasWord p b=true) (c : hasWord q b=true) (d : p≠q)
    (x : Bad o (loopAt p q)) : False := by
  induction b with
  | nil => contradiction
  | cons z b ih =>
    obtain ⟨r,t⟩ := z
    rw [cert,Bool.and_eq_true] at ok
    change ((r==p) || hasWord p b)=true at a
    change ((r==q) || hasWord q b)=true at c
    rcases Bool.or_eq_true_iff.mp a with e|a
    · obtain rfl := eq_of_beq e
      exact one_valid u good ok.1 ((Bool.or_eq_true_iff.mp c).resolve_left
        (fun h => d (eq_of_beq h))) x
    rcases Bool.or_eq_true_iff.mp c with e|c
    · obtain rfl := eq_of_beq e
      exact one_valid u good ok.1 a (opposite_loop ▸ x.rev)
    · exact ih ok.2 a c

def readyPage (v : FourByFour.Board) (models : List Script) (sheet : Sheet) :=
  sheet.exceptions.all (cert v models)

theorem sheet_excludes {sheet : Sheet} {y z : Nat}
    (u : gaps o.home=v) (good : models.all neutral=true) (ok : readyPage v models sheet=true)
    (h : Tight o p q) (c : y%2^64=z%2^64)
    (a : sheet.inspect y p.reverse=true) (b : sheet.inspect z q.reverse=true) : False := by
  unfold Sheet.inspect at a b
  rw [c] at a
  dsimp only at a b
  split at a
  · rename_i t
    rw [ite_eq_left t] at b
    exact h.noShared a b
  · rename_i t
    rw [ite_eq_right t] at b
    have e : cert v models (sheet.exceptions[sheet.pick (z%2^64)-64]?.getD [])=true := by
      cases k : sheet.exceptions[sheet.pick (z%2^64)-64]? with
      | none => rfl
      | some r => exact List.all_eq_true.mp ok _ (List.mem_of_getElem? k)
    apply paired u good e a b (distinct_pair h)
    simp only [loopAt,List.reverse_reverse]
    exact h.bad

#print axioms sheet_excludes
end FourByFour.Fence
