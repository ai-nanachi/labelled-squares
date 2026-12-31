import Schedules
namespace FourByFour.Schedule
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

-- Exposing the first levels bounds kernel memory at checking time.
def layer (p : Script) :=
  ((offers p).filter fun m => !(back (remap (locate p) m) (sites p).reverse)).map
    (fun m => p++[m])

theorem step_up (p : Script) (k : Nat)
    (ok : ∀ q∈layer p, tree q k=true) : tree p (k+1)=true := by
  rw [tree]; dsimp only
  split
  · rfl
  apply List.all_eq_true.mpr
  intro m u
  cases z : back (remap (locate p) m) (sites p).reverse with
  | true => simp
  | false =>
    have h : p++[m]∈layer p :=
      List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨u,by simp [z]⟩,rfl⟩
    simp [ok _ h]

-- Independent pieces of the complete, non-random search.
theorem node012345 : tree [(0,1),(2,3),(4,5)] 5=true := by decide +kernel
theorem node012341 : tree [(0,1),(2,3),(4,1)] 5=true := by decide +kernel
theorem node012343 : tree [(0,1),(2,3),(4,3)] 5=true := by decide +kernel
theorem node012305 : tree [(0,1),(2,3),(0,5)] 5=true := by decide +kernel
theorem node012303 : tree [(0,1),(2,3),(0,3)] 5=true := by decide +kernel
theorem node012325 : tree [(0,1),(2,3),(2,5)] 5=true := by decide +kernel
theorem node012321 : tree [(0,1),(2,3),(2,1)] 5=true := by decide +kernel
theorem node012145 : tree [(0,1),(2,1),(4,5)] 5=true := by decide +kernel
theorem node012141 : tree [(0,1),(2,1),(4,1)] 5=true := by decide +kernel
theorem node012105 : tree [(0,1),(2,1),(0,5)] 5=true := by decide +kernel
theorem node012101 : tree [(0,1),(2,1),(0,1)] 5=true := by decide +kernel
theorem node012125 : tree [(0,1),(2,1),(2,5)] 5=true := by decide +kernel
theorem node010345 : tree [(0,1),(0,3),(4,5)] 5=true := by decide +kernel
theorem node010341 : tree [(0,1),(0,3),(4,1)] 5=true := by decide +kernel
theorem node010343 : tree [(0,1),(0,3),(4,3)] 5=true := by decide +kernel
theorem node010305 : tree [(0,1),(0,3),(0,5)] 5=true := by decide +kernel
theorem node010301 : tree [(0,1),(0,3),(0,1)] 5=true := by decide +kernel

theorem node0123 : tree [(0,1),(2,3)] 6=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(2,3),(4,5)],
    [(0,1),(2,3),(4,1)],
    [(0,1),(2,3),(4,3)],
    [(0,1),(2,3),(0,5)],
    [(0,1),(2,3),(0,3)],
    [(0,1),(2,3),(2,5)],
    [(0,1),(2,3),(2,1)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node012345
  · exact node012341
  · exact node012343
  · exact node012305
  · exact node012303
  · exact node012325
  · exact node012321

theorem node0121 : tree [(0,1),(2,1)] 6=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(2,1),(4,5)],
    [(0,1),(2,1),(4,1)],
    [(0,1),(2,1),(0,5)],
    [(0,1),(2,1),(0,1)],
    [(0,1),(2,1),(2,5)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact node012145
  · exact node012141
  · exact node012105
  · exact node012101
  · exact node012125

theorem node0103 : tree [(0,1),(0,3)] 6=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(0,3),(4,5)],
    [(0,1),(0,3),(4,1)],
    [(0,1),(0,3),(4,3)],
    [(0,1),(0,3),(0,5)],
    [(0,1),(0,3),(0,1)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact node010345
  · exact node010341
  · exact node010343
  · exact node010305
  · exact node010301

theorem node01 : tree [(0,1)] 7=true := by
  apply step_up
  intro q h
  change q∈[[(0,1),(2,3)],
    [(0,1),(2,1)],
    [(0,1),(0,3)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact node0123
  · exact node0121
  · exact node0103

theorem tree_all : tree [] 8=true := by
  apply step_up
  intro q h
  change q∈[[(0,1)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact node01

#print axioms tree_all
end FourByFour.Schedule
