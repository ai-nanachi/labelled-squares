/- Combining the cross and double-fork witnesses with verified access
   paths. The upper bound is unconditional for every labelled start. -/
import VacancyWalk
import Plans
import NoCrossing
namespace FourByFour.Schedule
open FourByFour.Compression
open LabelledSquare LabelledSquare.Statement LabelledSquare.Projection

variable {v : Board} {p : Script}

theorem from_keys (h : v∈keys) : Every v 8 := by
  intro o t
  exact exists_eight.mpr (t.symm ▸ h)

theorem double_passage (h : v∈exceptional) : Every v 12 := by
  obtain ⟨⟨z,a,w⟩,u,rfl⟩ := List.mem_map.mp h
  have j := List.all_eq_true.mp check12 _ u
  cases e : play start a with
  | none => simp [verify12,e] at j
  | some s =>
    simp only [verify12,e,Bool.and_eq_true,beq_iff_eq] at j
    obtain ⟨⟨⟨⟨gg,l⟩,c⟩,x⟩,k⟩ := j
    obtain ⟨b,m⟩ := runEnd Shortest.start13.good Shortest.start13.size e
    let o : Origin 13 := ⟨s,b,m⟩
    have r : Signal.Reach s := ⟨a,e⟩
    have y : Hits o 12 := hits_iff.mpr ⟨_,c,l,
      records_nonzero o c (records_fee r c k),silent_zero o c x⟩
    change gaps o.home=z at gg
    exact gg ▸ every_from_one y

theorem correct (r : fits (v,p)=true) : Every v (proposal v) ∧ proposal v≤18 := by
  cases a : play v (p.map Prod.swap) with
  | none => simp [fits,a] at r
  | some u =>
    simp only [fits,a,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
      beq_iff_eq,decide_eq_true_eq] at r
    refine ⟨fun o co => ?_,r.2⟩
    rcases r.1 with ⟨k,j⟩|⟨k,j⟩
    · rw [j];exact along_vacancies co a (from_keys k)
    · rw [j];exact along_vacancies co a (double_passage k)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem plan_census : menus.map Prod.fst=triples := by decide +kernel

theorem all_boards (o : Origin 13) :
    Hits o (proposal (gaps o.home)) ∧ proposal (gaps o.home)≤18 := by
  have x : gaps o.home∈menus.map Prod.fst := plan_census.symm ▸ holes_count o
  obtain ⟨⟨v,p⟩,a,t⟩ := List.mem_map.mp x
  change v=gaps o.home at t
  subst v
  have c := correct (List.all_eq_true.mp ready _ a)
  exact ⟨c.1 o rfl,c.2⟩

theorem keys_at_eight : keys.all (fun v => proposal v==8)=true := by decide +kernel

theorem exact_first_two (o : Origin 13) (m : proposal (gaps o.home)≤10) :
    IsLeast {k : Nat | Hits o k} (proposal (gaps o.home)) := by
  have y := (all_boards o).1
  refine ⟨y,?_⟩
  intro n h
  have c := lower_even y
  have d := lower_even (show Hits o n from h)
  by_cases a : proposal (gaps o.home)=10
  · rw [a]
    refine outside_ten ?_ h
    intro j
    have bad := eq_of_beq (List.all_eq_true.mp keys_at_eight _ j)
    omega
  · change proposal (gaps o.home)≤n;omega

#print axioms double_passage
#print axioms all_boards
end FourByFour.Schedule
