/- From a legal word back to the singular 1-simplex of its motion,
   modulo actual singular 2-boundaries. -/
import ToChains
import Thirteen

noncomputable section
open CategoryTheory
open scoped unitInterval
namespace LabelledSquare.Realize
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open LabelledSquare.Motion LabelledSquare.Measurement
open Corners Hull Reading
variable {n a b : ℕ} {s t : FourByFour.Board} {p : Sites n} {w : List Move}

def pathOf (h : OnBoard p s) (e : play s w=some t) : C(I,DF n) :=
  ⟨run h e,cont_run h e⟩
def initial (h : OnBoard p s) (adj : adjacent a b=true) (hb : b∉s) : C(I,DF n) :=
  ⟨drift (h.edge adj hb),drift_cont _⟩

theorem initial_count (h : OnBoard p s) (full : List.ofFn p=s)
    (adj : adjacent a b=true) (hb : b∉s) :
    Chain.val (initial h adj hb) = price (code n s) (code n (go s a b)) := by
  have fin : List.ofFn (after p (a,b))=go s a b := by rw [go,← full,List.map_ofFn];rfl
  let c := drift (h.edge adj hb) mid
  have hc := in_cell h adj hb 0
  have hd := in_cell h adj hb 1
  dsimp only at hc hd
  rw [drift_start h,nearest_layout h] at hc
  rw [drift_end (h.next adj hb),nearest_layout (h.next adj hb)] at hd
  rw [code_of full,code_of fin,price_eq hc hd]
  rfl

theorem path_count (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some t) :
    Chain.val (pathOf h e) = count n s w := by
  induction w generalizing s p with
  | nil => exact Chain.constant (home h)
  | cons m w ih =>
    obtain ⟨a,b⟩ := m
    obtain ⟨adj,ha,hb,k⟩ := Winding.legal_cons e
    have f : List.ofFn (after p (a,b))=go s a b := by rw [go,← full,List.map_ofFn];rfl
    have f₁ : (pathOf h e).comp Chain.early = initial h adj hb := by
      apply ContinuousMap.ext;intro u;apply Subtype.ext
      exact trans_l (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    have f₂ : (pathOf h e).comp Chain.late = pathOf (h.next adj hb) k := by
      apply ContinuousMap.ext;intro u;apply Subtype.ext
      exact trans_r (straight p (after p (a,b))) (motion (after p (a,b)) w) u
    rw [Chain.halves (pathOf h e),f₁,f₂,initial_count h full adj hb,ih (h.next adj hb) f k]
    simp only [count,sum,traceLine,List.map_cons,List.sum_cons,token,Dart.dst]
    rfl

theorem in_chains (h : OnBoard p s) (full : List.ofFn p=s) (e : play s w=some s) :
    Singular.loopClass (X:=TopCat.of (DF n)) (gridLoop h e).toContinuousMap
      ((gridLoop h e).source.trans (gridLoop h e).target.symm) ≫
      (Singular.K (TopCat.of (DF n))).homologyι 1 = count n s w :=
  (Singular.loop_rep _ _).trans (path_count h full e)

end LabelledSquare.Realize

namespace LabelledSquare.Thirteen
open FourByFour FourByFour.Compression FourByFour.Compression.Cells
open Realize

theorem grid_double : inGrid + inGrid = 0 := by
  have h : inGrid ≫ (Singular.K (TopCat.of (DF 13))).homologyι 1 =
      Realize.sum 13 (traceLine start path) :=
    in_chains board list_labels legal_closed
  apply (cancel_mono ((Singular.K (TopCat.of (DF 13))).homologyι 1)).mp
  erw [Preadditive.add_comp,Limits.zero_comp,h,← Realize.sum_append]
  exact Realize.respects chain_order.2.2

theorem squares_double : inSquares + inSquares = 0 := by
  rw [inSquares,← Preadditive.add_comp,grid_double,Limits.zero_comp]

end LabelledSquare.Thirteen

namespace LabelledSquare.Statement
theorem obstruction_double : obstruction + obstruction = 0 := by
  rw [obstruction,← Preadditive.add_comp,Thirteen.squares_double,Limits.zero_comp]

theorem order_two_kernel :
    ∃ c : (integral 1).obj (TopCat.of (Squares 13)), c≠0 ∧ c+c=0 ∧
      (integral 1).map (takeCentres 13) c=0 := by
  refine ⟨obstruction (1:ℤ),?_,?_,?_⟩
  · intro e
    apply nonzero
    apply AddCommGrpCat.ext
    intro z
    change ℤ at z
    change obstruction.hom z=0
    change obstruction.hom (1:ℤ)=0 at e
    calc
      _ = obstruction.hom (z • (1:ℤ)) := by simp
      _ = 0 := by rw [map_zsmul,e,smul_zero]
  · exact congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Squares 13)) =>
      u (1:ℤ)) obstruction_double
  · exact congrArg (fun u : Singular.R ⟶ (integral 1).obj (TopCat.of (Points 13)) =>
      u (1:ℤ)) vanishes

#print axioms order_two_kernel
end LabelledSquare.Statement
