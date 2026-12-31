/- The exact minimum at each ordered starting board. No certificates
   or search parameters appear in the statement about homology. -/
import AllNine

noncomputable section
namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Projection LabelledSquare.Statement
open Compression
open FourByFour

/-- The length counts unit slides by individual squares. -/
def NonzeroKernel (o : Origin 13) (k : Nat) : Prop :=
  ∃ (w : List Move) (e : play o.home w=some o.home),
    w.length=k ∧ liftClass o e (1:ℤ)≠0 ∧ centreH 13 (liftClass o e (1:ℤ))=0

theorem least_at (o : Origin 13) :
    IsLeast {k : Nat | NonzeroKernel o k} (proposal (gaps o.home)) := by
  have h := sharp_of_nine Fence.all_nine o
  exact ⟨hits_iff.mp h.1,fun _ p => h.2 (hits_iff.mpr p)⟩

def StartsAt (v : Board) (k : Nat) : Prop :=
  ∃ o : Origin 13, gaps o.home=v ∧ IsLeast {n | NonzeroKernel o n} k

theorem starts_iff (v : Board) (k : Nat) :
    StartsAt v k ↔ v∈triples ∧ proposal v=k := by
  constructor
  · rintro ⟨o,rfl,h⟩
    exact ⟨holes_count o,(least_at o).unique h⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨o,rfl⟩ := triple_is_real q
    exact ⟨o,rfl,least_at o⟩

def census (k : Nat) := Nat.card {v // StartsAt v k}

theorem census_eq (k : Nat) : census k=population k :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun v => starts_iff v k))

theorem distribution :
    [census 8, census 10, census 12, census 14, census 16, census 18] =
      [40,144,216,116,40,4] := by
  simp only [census_eq]
  exact bound_profile

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

theorem worst : IsLeast {upper : Nat | ∀ o : Origin 13,
    ∃ k≤upper, NonzeroKernel o k} 18 := by
  constructor
  · intro o
    exact ⟨_,(all_boards o).2,(least_at o).1⟩
  · intro r hr
    obtain ⟨o,e⟩ := triple_is_real (v:=[0,3,12]) (by decide +kernel)
    obtain ⟨k,z,t⟩ := hr o
    have a := (least_at o).2 t
    rw [e] at a
    exact le_trans a z

theorem corners_only (o : Origin 13) :
    IsLeast {k | NonzeroKernel o k} 18 ↔
      gaps o.home ∈ [[0,3,12],[0,3,15],[0,12,15],[3,12,15]] := by
  have h : triples.all (fun v => (proposal v==18) ==
      ([[0,3,12],[0,3,15],[0,12,15],[3,12,15]] : List Board).contains v)=true := by
    decide +kernel
  have c := eq_of_beq (List.all_eq_true.mp h _ (holes_count o))
  rw [← List.contains_iff_mem,←c,beq_iff_eq]
  exact ⟨fun x => (least_at o).unique x,fun e => e ▸ least_at o⟩

#print axioms least_at
#print axioms distribution
#print axioms worst
#print axioms corners_only
end FourByFour.Schedule
