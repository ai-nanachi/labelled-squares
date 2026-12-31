/- Initial coordinate orders persist weakly on every bent cross loop.
   For a stationary label we use integrality of its position and the
   moving label's range of at most one on either side of its start. -/
import EveryStart
import StraightFill

namespace FourByFour.Schedule
open LabelledSquare LabelledSquare.Motion LabelledSquare.Reading
open Compression
open scoped unitInterval

def mobile (w : Script) := (allowed w).filter (w.map Prod.fst).contains

def closeDigit (d : Fin 2) (x i : Nat) : Bool :=
  (digit x d ≤ digit i d+1) && (digit i d ≤ digit x d+1)

def limited (d : Fin 2) (x : Nat) : Nat → Script → Bool
  | u,[] => closeDigit d x u
  | u,m::q => closeDigit d x u && limited d x (jump m u) q

def ordered (d : Fin 2) (w : Script) : Bool :=
  let c := mobile w
  c.all fun i => limited d i i w && c.all fun j => digit j d ≤ digit i d || weak d i j w

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem horizontal : family.all (ordered 0)=true := by decide +kernel
theorem vertical : family.all (ordered 1)=true := by decide +kernel

variable {x y j u : Nat} {d : Fin 2} {w : Script}

theorem still (a : j∉w.map Prod.fst) : limited d j j w=true := by
  induction w with
  | nil => simp [limited,closeDigit]
  | cons m q ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at a
    simp [limited,jump,a.1,closeDigit,ih a.2]

theorem right_fixed (k : j∉w.map Prod.fst) (e : limited d x u w=true)
    (a : digit x d < digit j d) : weak d u j w=true := by
  induction w generalizing u with
  | nil =>
    simp only [limited,closeDigit,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [weak,decide_eq_true_eq];omega
  | cons m q ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at k
    rw [limited,Bool.and_eq_true] at e
    obtain ⟨b,v⟩ := e
    simp only [closeDigit,Bool.and_eq_true,decide_eq_true_eq] at b
    rw [weak,Bool.and_eq_true,decide_eq_true_eq,show jump m j=j by simp [jump,k.1]]
    exact ⟨by omega,ih k.2 v⟩

theorem left_fixed (k : j∉w.map Prod.fst) (e : limited d x u w=true)
    (a : digit j d < digit x d) : weak d j u w=true := by
  induction w generalizing u with
  | nil =>
    simp only [limited,closeDigit,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [weak,decide_eq_true_eq];omega
  | cons m q ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at k
    rw [limited,Bool.and_eq_true] at e
    obtain ⟨b,v⟩ := e
    simp only [closeDigit,Bool.and_eq_true,decide_eq_true_eq] at b
    rw [weak,Bool.and_eq_true,decide_eq_true_eq,show jump m j=j by simp [jump,k.1]]
    exact ⟨by omega,ih k.2 v⟩

theorem monotonicity (k : KernelWord w) (a : x∈allowed w) (b : y∈allowed w)
    (lt : digit x d < digit y d) : weak d x y w=true := by
  have c := (kernel_iff _).mp k
  have m : ordered d w=true := by
    fin_cases d
    · exact List.all_eq_true.mp horizontal _ c
    · exact List.all_eq_true.mp vertical _ c
  have test (j : Nat) (hj : j∈mobile w) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp m j hj)
  by_cases v : x∈w.map Prod.fst
  · obtain ⟨l,o⟩ := test _ (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr v⟩)
    by_cases z : y∈w.map Prod.fst
    · have h := List.all_eq_true.mp o y (List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩)
      exact (Bool.or_eq_true_iff.mp h).resolve_left (fun p => lt.not_ge (of_decide_eq_true p))
    · exact right_fixed z l lt
  · by_cases z : y∈w.map Prod.fst
    · exact left_fixed v (test _ (List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩)).1 lt
    · exact right_fixed z (still v) lt

variable (o : Origin 13) (e : play o.home w=some o.home)

theorem coordinate (k : KernelWord w) {i j : Fin 13}
    (lt : digit (seats o.home o.size i) d < digit (seats o.home o.size j) d) :
    Chamber.Before (gridCentres 13 (home (onBoard o.good o.size))).val
      (pointLoop (onBoard o.good o.size) e) i j := by
  have p := onBoard o.good o.size
  have sub {i : Nat} : i∈o.home ↔ i∈allowed w := (occupancy o e k).mem_iff
  have h := monotonicity k (sub.mp (p.mem i)) (sub.mp (p.mem j)) lt
  refine ⟨d,?_,fun t => ?_⟩
  · change (digit (seats o.home o.size i) d : ℝ) + 1/2 <
      (digit (seats o.home o.size j) d : ℝ) + 1/2
    exact add_lt_add_left (by exact_mod_cast lt) _
  · change motion (seats o.home o.size) w t i d + 1/2 ≤
      motion (seats o.home o.size) w t j d + 1/2
    exact add_le_add (weak_le (p:=seats o.home o.size) (i:=i) (j:=j) h t) le_rfl

theorem lined_up (k : KernelWord w) :
    Chamber.Compatible (gridCentres 13 (home (onBoard o.good o.size))).val
      (pointLoop (onBoard o.good o.size) e) := by
  intro i j h
  have ne := (onBoard o.good o.size).inj.ne h
  obtain ⟨d,hd⟩ : ∃ d, digit (seats o.home o.size i) d ≠ digit (seats o.home o.size j) d := by
    by_contra! b
    have r := b 0
    have s := b 1
    simp [digit] at r s
    omega
  rcases lt_or_gt_of_ne hd with lt|lt
  · exact .inl (coordinate o e k lt)
  · exact .inr (coordinate o e k lt)

theorem all_contract (k : KernelWord w) :
    (pointLoop (onBoard o.good o.size) e).Homotopic (Path.refl _) :=
  ⟨Chamber.linear_filling (lined_up o e k)⟩

#print axioms monotonicity
#print axioms all_contract
end FourByFour.Schedule
