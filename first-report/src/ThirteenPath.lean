/- The 16-move thirteen-square witness, using the exact word and labelling
   of Witness.lean. We prove triviality of its based LOOP of centres.
   The square motion itself is not contracted here. -/
import PlaneCheck

noncomputable section
open scoped unitInterval
namespace LabelledSquare.Thirteen
open FourByFour LabelledSquare.Motion

def labels : Sites 13 := fun i => if i.val<4 then i.val else i.val+3

theorem list_labels : List.ofFn labels = start := by decide +kernel

theorem increasing : StrictMono labels := by
  intro i j h
  simp only [labels];split_ifs <;> omega

theorem board : OnBoard labels start := by
  constructor
  · intro i; unfold labels; split <;> omega
  · intro i; rw [← list_labels]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · exact increasing.injective

/-- Use the initial column and twice the initial row, moving the
    second label of each exchanging pair halfway towards the central
    row in the row ordering. Only strict orders matter. -/
def marker : ACode := fun x d =>
  if d = 0 then x%4 else if x=1 then 1 else if x=10 then 3 else 2*(x/4)

set_option maxHeartbeats 1800000 in
theorem all_orders : (pairs start).all (fun e => pass marker path e.1 e.2)=true := by
  decide +kernel

def tilesLoop := gridLoop board legal_closed
def projected := pointLoop board legal_closed

theorem all_times (r : I) :
    Grid (tilesLoop r).val ∧ Tiles (tilesLoop r).val ∧
    gridCentres 13 (tilesLoop r) = projected r :=
  ⟨(tilesLoop r).property, physical board legal_closed r, rfl⟩

theorem actual_winding (i j : Fin 13) (lt : i < j) (k : ℤ) :
    Count tilesLoop i j k ↔ k=0 := by
  rw [tilesLoop, real_count board legal_closed i j lt.ne k]
  rw [winding_zero (board.mem i) (board.mem j) (increasing lt)]

theorem points_contract :
    projected.Homotopic (Path.refl (gridCentres 13 (home board))) :=
  contract_pairs board legal_closed (by decide +kernel) all_orders

/-- All conclusions concern the same original 16-step labelled loop. -/
theorem witness :
    List.ofFn labels = start ∧ path.length = 16 ∧ (pairs start).length = 78 ∧
    play start path = some start ∧
    (∀ r, Grid (tilesLoop r).val ∧ Tiles (tilesLoop r).val ∧
      gridCentres 13 (tilesLoop r) = projected r) ∧
    (∀ i j : Fin 13, i<j → ∀ k, Count tilesLoop i j k ↔ k=0) ∧
    projected.Homotopic (Path.refl (gridCentres 13 (home board))) :=
  ⟨list_labels, size_witness.2.1, size_witness.2.2, legal_closed, all_times,
    actual_winding, points_contract⟩

#print axioms points_contract
#print axioms witness
end LabelledSquare.Thirteen
