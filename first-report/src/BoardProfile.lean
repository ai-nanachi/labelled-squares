/- The distribution of the constructive bounds. Shorter words have
   been excluded in Lean for the first two rows, at all labellings. -/
import BoardPlan

namespace FourByFour.Schedule
open FourByFour.Compression

noncomputable def population (n : Nat) :=
  Nat.card {v // v∈triples ∧ proposal v=n}

def freq (n : Nat) := (triples.filter (fun v => proposal v==n)).length

theorem pop_eq (n : Nat) : population n = freq n :=
  counter _ (total_triples.1.filter _) (fun v => by rw [List.mem_filter,beq_iff_eq])

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem computed :
    [freq 8, freq 10, freq 12, freq 14, freq 16, freq 18] =
      [40,144,216,116,40,4] := by decide +kernel

theorem bound_profile :
    [population 8, population 10, population 12, population 14,
      population 16, population 18] = [40,144,216,116,40,4] := by
  simp only [pop_eq];exact computed

theorem up_to_eighteen (o : Origin 13) :
    ∃ k, 8 ≤ k ∧ k ≤ 18 ∧ k%2=0 ∧ Hits o k := by
  obtain ⟨x,b⟩ := all_boards o
  exact ⟨_,(lower_even x).1,b,(lower_even x).2,x⟩

#print axioms bound_profile
#print axioms exact_first_two
#print axioms up_to_eighteen
end FourByFour.Schedule
