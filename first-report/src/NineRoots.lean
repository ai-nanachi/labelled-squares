/- Reduce the universal sharpness assertion to nine named triples.
   This module separately proves both implications of the reduction.
   It does not assume the unresolved nine inequalities as facts. -/
import Ascent
import SpatialWords

namespace FourByFour.Schedule
open FourByFour.Compression
variable {v : Board} {p : Script} {s : List Bool} {n : Nat}

def Lower (v : Board) (k : Nat) : Prop :=
  ∀ o : Origin 13, gaps o.home=v → ∀ n, Hits o n → k≤n

def Nine : Prop := ∀ j∈summits, Lower j (proposal j)

theorem ascend (a : succeeds (v,p,s)=true) (h : Nine) : Lower v (proposal v) := by
  intro o e n hn
  cases p₀ : play v (p.map Prod.swap) with
  | none => simp [succeeds,p₀] at a
  | some u =>
    simp only [succeeds,p₀,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at a
    subst v
    obtain ⟨b,go,f⟩ := travel (dual_start o) p₀
    have x : Hits b (n+2*(undo p).length) := detour (undo_play go) hn
    obtain ⟨c,hc,y⟩ := compositions s x
    rw [f] at hc
    have r := h _ a.1 c hc _ y
    simp only [undo,List.length_map,List.length_reverse] at r
    have t := a.2.trans r
    omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem climb_census : climbs.map Prod.fst=triples := by decide +kernel

theorem sharp_of_nine (z : Nine) (o : Origin 13) :
    IsLeast {n : Nat | Hits o n} (proposal (gaps o.home)) := by
  refine ⟨(all_boards o).1,?_⟩
  have t : gaps o.home∈climbs.map Prod.fst := climb_census.symm ▸ holes_count o
  obtain ⟨⟨v,p,s⟩,k,r⟩ := List.mem_map.mp t
  change v=gaps o.home at r
  subst v
  exact fun _ y => ascend (List.all_eq_true.mp all_climbs _ k) z o rfl _ y

theorem nine_iff : Nine ↔ ∀ o : Origin 13,
    IsLeast {n : Nat | Hits o n} (proposal (gaps o.home)) := by
  refine ⟨sharp_of_nine,?_⟩
  intro z j _ o h n u
  rw [←h]
  exact (z o).2 u

theorem which_nine : Nine ↔
    Lower [0,1,2] 12 ∧ Lower [0,1,3] 12 ∧ Lower [0,1,4] 12 ∧
    Lower [0,1,15] 16 ∧ Lower [0,2,5] 12 ∧ Lower [0,2,6] 12 ∧
    Lower [0,3,12] 18 ∧ Lower [0,5,15] 16 ∧ Lower [0,6,15] 16 := by
  simp only [Nine,summits,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  rfl

theorem test_one_order {k : Nat} (o : Origin 13) (x : gaps o.home=v)
    (h : ∀ m, Hits o m → k≤m) : Lower v k := by
  intro b hb n hn
  exact h _ (hits_transfer (perm_gaps b o (hb.trans x.symm)) hn)

#print axioms which_nine
#print axioms nine_iff
end FourByFour.Schedule
