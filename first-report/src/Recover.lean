/- Recover every free coordinate of the square-space groups by
   continuous winding of the actual projected centres. -/
import ProjectLoop

noncomputable section
open CategoryTheory
namespace LabelledSquare.Projection
open FourByFour FourByFour.Compression
open Statement Classification Reading

variable {n : ℕ} (o : Origin n)

def label (r : ℕ) (l : 1≤r) (h : r≤n) : Fin n :=
  let v := FourByFour.Motion.covers o.good r l (h.trans_eq o.size.symm)
  let g : v.choose ∈ List.ofFn (seats o.home o.size) := by
    rw [seats_list]
    exact v.choose_spec.1
  (List.mem_ofFn.mp g).choose

theorem selected (r : ℕ) (l : 1≤r) (h : r≤n) :
    FourByFour.Motion.rank o.home (seats o.home o.size (label o r l h))=r := by
  let v := FourByFour.Motion.covers o.good r l (h.trans_eq o.size.symm)
  have g : v.choose ∈ List.ofFn (seats o.home o.size) := by
    rw [seats_list]
    exact v.choose_spec.1
  exact (congrArg (FourByFour.Motion.rank o.home) (List.mem_ofFn.mp g).choose_spec).trans
    v.choose_spec.2

theorem distinct {i j : ℕ} (l : 1 ≤ i) (h : i < j) (u : j≤n) :
    label o i l (h.le.trans u) ≠ label o j (l.trans h.le) u := by
  intro e
  have v := selected o i l (h.le.trans u)
  rw [e,selected] at v
  exact h.ne v.symm

def read12 (o : Origin 12) : PointH 12 →+ (Strip.Pair → ℤ) :=
  AddMonoidHom.mk' (fun a k => winding (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (winding (distinct o k.lo k.lt k.hi)) x y)

def read13 (o : Origin 13) : PointH 13 →+ (Pair13 → ℤ) :=
  AddMonoidHom.mk' (fun a k => winding (distinct o k.lo k.lt k.hi) a)
    (fun x y => funext fun k => map_add (winding (distinct o k.lo k.lt k.hi)) x y)

theorem recover12 (o : Origin 12) (x : SquareH 12) :
    read12 o (centreH 12 x) = twelve o x := by
  obtain ⟨w,e,rfl⟩ := rep o Cells.dozen x
  change read12 o _=coordinates12 o (toValues o Cells.dozen _)
  rw [code_of_loop]
  funext k
  have h := onBoard o.good o.size
  exact (winding_loop o e (distinct o k.lo k.lt k.hi)).trans
    (o.count12 e _ (h.mem _) _ (h.mem _) k (selected o _ _ _) (selected o _ _ _))

theorem recover13 (o : Origin 13) (x : SquareH 13) :
    read13 o (centreH 13 x) = (thirteen o x).1 := by
  obtain ⟨w,e,rfl⟩ := rep o Cells.extra x
  change read13 o _=(coordinates13 o (toValues o Cells.extra _)).1
  rw [code_of_loop]
  funext k
  have h := onBoard o.good o.size
  exact (winding_loop o e (distinct o k.lo k.lt k.hi)).trans
    ((o.count13 e).2 _ (h.mem _) _ (h.mem _) k (selected o _ _ _) (selected o _ _ _))

theorem mono12 : Function.Injective (centreH 12) := by
  let o := Cells.vertex Cells.dozen
  intro x y h
  exact (twelve o).injective (by rw [← recover12,← recover12,h])

theorem onto12 (o : Origin 12) : Function.Surjective (read12 o) := by
  intro t
  exact ⟨centreH 12 ((twelve o).symm t),by rw [recover12,AddEquiv.apply_symm_apply]⟩

theorem onto13 (o : Origin 13) : Function.Surjective (read13 o) := by
  intro t
  exact ⟨centreH 13 ((thirteen o).symm (t,0)),by rw [recover13,AddEquiv.apply_symm_apply]⟩

/-- Even without a calculation of the target group, the actual kernel
    for thirteen labels has exactly two elements. -/
theorem kernel13 :
    ∃ τ : SquareH 13, τ≠0 ∧ τ+τ=0 ∧ ∀ x, centreH 13 x=0 ↔ x=0 ∨ x=τ := by
  obtain ⟨τ,ne,d,hτ⟩ := Statement.order_two_kernel
  let o := Cells.vertex Cells.extra
  let e := thirteen o
  have g (x : SquareH 13) (h : centreH 13 x=0) : (e x).1=0 :=
    (recover13 o x).symm.trans ((congrArg (read13 o) h).trans (map_zero _))
  have nz (x : SquareH 13) (h : centreH 13 x=0) (n : x≠0) : (e x).2=1 := by
    have p : ∀ t : ZMod 2, t=0 ∨ t=1 := by decide +kernel
    exact (p _).resolve_left (fun z => n (e.injective ((Prod.ext (g x h) z).trans (map_zero e).symm)))
  refine ⟨τ,ne,d,fun x => ⟨fun h => ?_,?_⟩⟩
  · by_cases n : x=0
    · exact Or.inl n
    right
    apply e.injective
    exact Prod.ext ((g x h).trans (g τ hτ).symm) ((nz x h n).trans (nz τ hτ ne).symm)
  · rintro (rfl|rfl)
    · exact map_zero _
    · exact hτ

#print axioms recover12
#print axioms recover13
#print axioms mono12
#print axioms kernel13
end LabelledSquare.Projection
